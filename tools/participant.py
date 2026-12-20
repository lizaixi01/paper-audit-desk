"""参与者的派活循环。命令行与 MCP 共用，不需要常驻服务。stdin 接收一份 JSON，stdout 返回下一步。"""
import functools
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time

import desk
import lean_check as lc
import lean_store
import participant_progress

ROOT = Path(__file__).resolve().parents[1]
LOCK = threading.Lock()
AUTH = threading.Lock()
LAST_LOGIN = (0, None)
COMPILE = threading.Lock()
PUBLISH = threading.BoundedSemaphore(4)
POLL_LOCKS = [threading.Lock() for _ in range(64)]
ORDERS = ('bounty', 'latest', 'standard')
MODULE = re.compile(r'A\d+(?:s\d+)?')
CHECKED = set()


def current_user():
    """只合并时间重叠的 gh 身份查询。上一轮结束后换账号立即生效。"""
    global LAST_LOGIN
    started = time.monotonic()
    with AUTH:
        if LAST_LOGIN[0] <= started:
            user = desk.me()
            LAST_LOGIN = (time.monotonic(), user)
        return LAST_LOGIN[1]


def git(*args):
    p = subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, timeout=90)
    if p.returncode:
        raise RuntimeError('同步主分支失败。请在完整的审计台项目中运行，并检查网络。')
    return p.stdout


def snapshot():
    # 同一批 Agent 共享短暂的只读快照。确认新回执时主动失效。
    return _snapshot(int(time.monotonic() / 5))


def shared_index(plan):
    """同机的不同进程也复用同一个 Git 版本。拿到新回执立即刷新。"""
    head = plan.get('head', {})
    if 0 <= time.time() - head.get('at', 0) < 5:
        try:
            return load_index(head['ref'])
        except RuntimeError:  # 在另一个项目副本里启动，先拉取缺少的提交。
            pass
    index = snapshot()
    if re.fullmatch('[a-f0-9]{40,64}', index['ref']):
        plan['head'] = dict(ref=index['ref'], at=time.time())
    return index


@functools.lru_cache(maxsize=1)
def _snapshot(tick):
    """同一轮只读一个提交，增量拉取，不切换分支，不动用户文件。只读主表，不下载审核证据。"""
    if not re.fullmatch(r'[\w.-]+/[\w.-]+', desk.REPO):
        raise ValueError('仓库名无效')
    ref = 'refs/paper-audit/participant'
    git('fetch', '--quiet', '--no-tags', '--no-write-fetch-head', '--filter=blob:none',
        f'https://github.com/{desk.REPO}.git', f'+refs/heads/main:{ref}')
    return load_index(git('rev-parse', ref).decode().strip())


@functools.lru_cache(maxsize=1)
def load_index(ref):
    names = set(git('ls-tree', '--name-only', ref + ':data').decode().splitlines())

    def read(name):
        return json.loads(git('show', f'{ref}:data/{name}.json'))

    return dict(ref=ref, lean=read('lean'), leases=read('claims'), tasks=read('tasks'),
                duties=read('duties') if 'duties.json' in names else {},
                turns=read('review_turns') if 'review_turns.json' in names else {},
                receipts=read('claim_batches') if 'claim_batches.json' in names else {},
                credits=read('lean_credits'))


def choices(index, user, plan):
    """按偏好挑下一篇，不抢占整个名单。精确编号不可用时不换题。"""
    leases = index['leases']
    owned = {f['paper'] for f in index['lean']['forms'].values()
             if not (f.get('second_of') or f.get('all_skipped') or f.get('user') == 'desk-ai')}
    def eligible(t):
        pid = t['id']
        if pid in owned or pid in plan['papers'] or pid in plan['skipped']:
            return False
        if plan['paper'] and pid != plan['paper']:
            return False
        if plan['topic'] and desk.topic_id(t.get('topic')) != plan['topic']:
            return False
        if t.get('skip_reports') and not plan['paper']:
            return False
        c = leases.get(pid, {})
        return (not c or (c.get('status') == 'done' and c.get('leads'))
                or (c.get('status') == 'check' and user not in c.get('auditors', [])))

    def rank(t):
        if plan['order'] == 'latest':
            return (int(t.get('year') or 0), t.get('added_at') or '', t['id'])
        if plan['order'] == 'standard':
            c = leases.get(t['id'])
            return (-desk.lead_rank(c), (c or {}).get('status') == 'check', t.get('citations') or 0)
        return (desk.bounty(t), t.get('citations') or 0, t['id'])

    return sorted(filter(eligible, index['tasks']), key=rank, reverse=True)


def choose(index, user, plan):
    return next(iter(choices(index, user, plan)), None)


def work(index, user, plan):
    """顺序固定：系统复核、已领论文、计划内可修订或已冻结的命题、下一篇。"""
    lean, leases = index['lean'], index['leases']
    batch = index['turns'].get(user.lower(), [])
    if batch:
        removed = desk.replaced_claims(lean['forms'], lean['claims'])
        rows = desk.review_tasks(lean, index['duties'], user, [k for k in batch if k not in removed])
        if rows:
            receipt = index.get('receipts', {}).get(user.lower(), {})
            if receipt.get('kind') == 'review' and receipt.get('claim') == rows[0]['claim']:
                return dict(kind='parallel', paper=rows[0]['paper'])
            return dict(rows[0], remaining=len(rows))

    for pid, lease in leases.items():
        if (lease.get('status') == 'claimed' and lease.get('user', '').lower() == user.lower()
                and desk.plus_days(lease['at'], 1) > desk.now()):
            if lease.get('slot'):
                if lease['slot'] == 1 or pid == plan['paper']:
                    return dict(kind='parallel', paper=pid)
                continue
            if pid not in plan['papers'] and pid not in plan['skipped'] and (
                    plan['paper'] == pid or plan.get('requested') == pid):
                plan['papers'].append(pid)
            if pid not in plan['papers']:
                return dict(kind='other_lease', paper=pid, until=desk.plus_days(lease['at'], 1))
            return dict(kind='formalise', paper=pid, version=lease.get('version'), lease=lease.get('issue'),
                        until=desk.plus_days(lease['at'], 1))

    follow = next(followups(index, user, plan), None)
    if follow:
        return follow
    if len(plan['papers']) >= plan['count']:
        return None
    candidate = choose(index, user, plan)
    if not candidate:
        return dict(kind='unavailable', paper=plan['paper'])
    return dict(kind='claim', paper=candidate['id'], title=candidate.get('title'), bounty=desk.bounty(candidate),
                topic=candidate.get('topic'))


def followups(index, user, plan):
    lean = index['lean']
    todo, _, _ = desk.mine_rows(lean, index['leases'], user)
    seen = set()
    for row in todo:
        pid = row.get('paper')
        if pid not in plan['papers'] or pid in seen:
            continue
        if row['status'] in ('disputed', 'rewrite', 'incomplete'):
            fid = row.get('form') or row['claim'].split('.')[0]
            seen.add(pid)
            yield dict(kind='formalise', paper=pid, correction=row, version=lean['forms'][fid].get('version'))
        if row['status'] == 'frozen':
            fid = row['claim'].split('.')[0]
            ids = [r['claim'] for r in todo if r['status'] == 'frozen' and r['claim'].startswith(fid + '.')]
            seen.add(pid)
            yield dict(kind='solve', paper=pid, form=fid, claims=ids)


def progress(index, user, plan):
    credited = [r for r in index['credits'] if r.get('kind') == 'audit' and
                r.get('source', 'desk') == 'desk' and r.get('user', '').lower() == user.lower()]
    audits = {r['paper'] for r in credited if r.get('complete') is True}
    done = len(audits.intersection(plan['papers']))
    return dict(target=plan['count'], started=len(plan['papers']), completed=done,
                unfinished=len(plan['papers']) - done, skipped=len(plan['skipped']),
                partial=len(({r['paper'] for r in credited} - audits).intersection(plan['papers'])))


def source(ref, fid):
    if not MODULE.fullmatch(fid):
        raise ValueError('未知 Lean 模块')
    return git('show', f'{ref}:lean/Audit/{fid}.lean').decode()


def modules(task):
    if task['kind'] == 'equiv':
        return [task[k].split('.')[0] for k in ('claim', 'other')]
    return [task['form']] if task['kind'] == 'solve' else []


def correction_reason(index, cid):
    """主表只留判词类别。只在要修订时取对应的证据分片。"""
    bucket = hashlib.sha256(cid.encode()).digest()[0] % lean_store.BUCKETS
    path = f'{lean_store.BLOB_DIR}/{bucket:02x}.json'
    digest = desk.lean_parts(index['lean']).get(path)
    if not digest:
        return ''
    data = git('show', f"{index['ref']}:data/{path}")
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError('审核证据与当前版本不一致，请重试')
    reviews = json.loads(data)['claims'].get(cid, {}).get('reviews', [])
    return next((r.get('note', '') for r in reversed(reviews) if r.get('verdict') == 'problem'), '')


def equiv_source(ref, cid):
    """等价证明只展示这一条和必要的定义，不泄露同篇其余盲写题。编译仍读完整模块。"""
    fid, target = cid.split('.')
    text = lc._without_comments(source(ref, fid))
    piece = lc.strip_unused_proofs(text, target_claims={target}, prune_defs=True)
    # 个别源文件中的声明相互依赖或缩进不规范，不能安全裁剪时不把其他命题发给作者。
    if set(re.findall(r'\bclaim_\d+\b', piece)) - {target}:
        return '本条依赖同篇其他命题，已隐藏模块。可提交等价证明试算，或等待审计台处理。'
    return piece


def describe(index, task):
    """一条盲写提交后，只对照该条。任务编号绑定本次操作。"""
    kind = task['kind']
    msg = {
        'second': '只读指定版本的原论文。不要看原版 Lean。用 import Mathlib 和 def claim_1 : Prop 盲写这一条，不附证明。',
        'equiv': '用 theorem solution 证明两版等价。不可用两边都真或都假的空洞证明。确有分歧就暂停并报告，等待系统裁决后续做。',
        'formalise': '按原文先交整篇命题。按编号填写 meta.claims 中的 name、label、original。写不出的在 skipped 逐条写 label 和 why。',
        'solve': '对本次列出的冻结命题批量交 theorem prove_claim_k 或 refute_claim_k。',
    }[kind]
    result = dict(task, message=msg, next='lean_check')
    if kind in ('second', 'formalise'):
        t = next((t for t in index['tasks'] if t['id'] == task['paper']), {})
        version = task.get('version') or ''
        pdf = t.get('pdf') if task['paper'].startswith('doi:') else None
        result['source'] = pdf or desk.paper_url(task['paper']) + (version if version.startswith('v') else '')
        result['assumptions'] = result.get('assumptions') or (index['lean'].get('models') or {}).get(task['paper']) or t.get('model', '')
    if kind == 'formalise':
        result['instructions'] = (ROOT / 'prompt' / 'lean-zh.md').read_text(encoding='utf-8')
        fix = task.get('correction') or {}
        if fix:
            result['message'] = fix['message']
            if fix.get('status') == 'disputed' and not fix.get('why'):
                result['correction'] = dict(fix, why=correction_reason(index, fix['claim']))
    if kind == 'equiv':
        result['goal'] = f"Audit.{task['claim']} ↔ Audit.{task['other']}"
        result['modules'] = {cid.split('.')[0]: equiv_source(index['ref'], cid)
                             for cid in (task['claim'], task['other'])}
    elif modules(task):
        result['modules'] = {fid: source(index['ref'], fid) for fid in modules(task)}
    return result


def ticket(task):
    return hashlib.sha256(json.dumps(task, sort_keys=True).encode()).hexdigest()[:20]


@functools.lru_cache(maxsize=1)
def check_dir():
    """本地复用 Mathlib 和增量 Lean 进程，临时模块不写进用户的 Git 工作区。"""
    temp = tempfile.TemporaryDirectory(prefix='paper-audit-')
    p = Path(temp.name)
    for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        shutil.copyfile(ROOT / 'lean' / name, p / name)
    for name in ('Audit', 'Sub', '.lake'):
        (p / name).mkdir()
    packages = ROOT / 'lean' / '.lake' / 'packages'
    if packages.is_dir() and not lc._mcp_checker_enabled():
        (p / '.lake' / 'packages').symlink_to(packages, target_is_directory=True)
    return temp


def check(index, task, lean, meta):
    """复用 CI 的四类校验，MaxLean 使用参与者自己配置的凭证。"""
    kind = task['kind']
    if not isinstance(lean, str) or len(lean.encode()) > lc.MAX_BYTES:
        raise ValueError(f'请传入 Lean 源码，最多 {lc.MAX_BYTES} 字节')
    if kind == 'formalise':
        meta = desk.read_meta(json.dumps(meta), 'meta')
        skipped = meta.get('skipped', [])
        if not isinstance(skipped, list) or any(not isinstance(k, dict) or not k.get('label')
                                                or not str(k.get('why') or '').strip() for k in skipped):
            return dict(ok=False, errors=['skipped 要逐条写 label 和 why'])
        issues = lc.meta_size_problems(meta)
        if not meta.get('claims'):
            if not skipped or lean.strip():
                issues.append('全部跳过时逐条填写 skipped，lean 传空字符串')
            return dict(ok=not issues, errors=issues)
        issues += desk.pair_problems(meta, lean) + lc.package_problems(meta, lean)
        if issues:
            return dict(ok=False, errors=issues)
    if not lean.strip():
        raise ValueError('请传入非空 Lean 源码')
    if kind == 'second' and (lc.attached(lean) or not re.search(r'(?m)^\s*def\s+claim_1\b', lean)):
        raise ValueError('第二版仅写 def claim_1 : Prop，不附证明')
    original = lc.LEAN
    try:
        lc.LEAN = Path(check_dir().name)
        for fid in modules(task):
            (lc.LEAN / 'Audit' / (fid + '.lean')).write_text(source(index['ref'], fid), encoding='utf-8')
        if not lc._mcp_checker_enabled():
            if not shutil.which('lake') or not (lc.LEAN / '.lake/packages/mathlib').exists():
                raise ValueError('请在 lean 目录准备好 Mathlib，或配置自己的 MaxLean 校验服务。')
            os.environ.setdefault('LEAN_LSP', '1')
        if kind == 'equiv':
            goal = f"Audit.{task['claim']} ↔ Audit.{task['other']}"
            return lc.check_solution(0, goal, lean, ['Audit.' + fid for fid in modules(task)])
        if kind == 'solve':
            return lc.check_batch_solution(0, task['form'], lean)
        names = ['claim_1'] if kind == 'second' else [r['name'] for r in meta['claims']]
        return lc.check_formalisation(0, lean, names)
    finally:
        lc.LEAN = original


def upload(task, lean, meta, model):
    """只允许提交刚才派给当前账号的指定目标，绝不执行返回的命令或读取 Agent 指定的文件。"""
    kind = task['kind']
    if kind == 'batch':
        desk.JSON = True
        body = json.dumps(dict(slots=task['slots'], papers=task['papers'], limit=task['limit']))
        url = desk.gh('--title', 'claim batch', body=body)
        return dict(status='pending', url=url)
    if kind == 'claim':
        desk.JSON = True
        pid = task['paper']
        url = desk.gh('--title', 'claim ' + pid, body='领取 ' + desk.paper_url(pid) + ' 进行审计。')
        return dict(status='pending', url=url)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp, 'input.lean')
        src.write_text(lean, encoding='utf-8')
        args = [sys.executable, str(ROOT / 'tools/desk.py'), kind]
        if kind == 'formalise':
            m = Path(tmp, 'meta.json')
            m.write_text(json.dumps(meta, ensure_ascii=False), encoding='utf-8')
            args.extend([task['paper'], str(m)])
        elif kind == 'solve':
            args.append(task['form'])
        else:
            args.append(task['claim'])
            if kind == 'equiv':
                args.append(task['other'])
        if kind != 'formalise' or meta.get('claims'):
            args.append(str(src))
        args.append('--json')
        if model:
            if not re.fullmatch(r'[a-zA-Z0-9][a-zA-Z0-9._:/+-]{0,127}', model):
                raise ValueError('请填真实的模型 id')
            args.extend(['--model', model])
        out = subprocess.run(args, capture_output=True, text=True, timeout=120)
        if not out.stdout.strip():
            raise RuntimeError(out.stderr.strip()[:500] or '提交未收到回执，请检查 GitHub 后再继续')
        r = json.loads(out.stdout)
        if r.get('status') in ('need_model', 'unknown_model'):
            r.update(next='submit', message='请填实际调用的 model。确实查不到时填 unknown。')
        return r


def plan_for(old, *, paper=None, topic=None, order=None, count=None, parallelism=None, start_new=False):
    if paper and not desk.paper_ref(paper):
        raise ValueError('请传入有效的 arXiv 编号或 DOI')
    prefs = dict(paper=desk.paper_ref(paper) if paper else None, topic=desk.topic_id(topic) if topic else None,
                 order=order, count=count, parallelism=parallelism)
    if parallelism is not None and (type(parallelism) is not int or not 1 <= parallelism <= desk.MAX_WORKERS):
        raise ValueError(f'parallelism 请选择 1 到 {desk.MAX_WORKERS} 之间的整数')
    if old and not start_new:
        old.setdefault('parallelism', 1)
        if any(v is not None and old[k] != v for k, v in prefs.items()):
            raise ValueError('已有不同的计划。无参数续做，或明确设置 start_new=true 另开计划。')
        return old
    if old.get('pending') or old.get('batch'):
        raise ValueError('有提交在等待回执，请先无参数调用 next_task')
    if old.get('jobs') or old.get('active'):
        raise ValueError('还有 Agent 正在工作，先用原计划的 worker 续做。')
    if prefs['order'] not in (None, *ORDERS) or (count is not None and (type(count) is not int or count < 1)):
        raise ValueError('order 选 bounty、latest 或 standard，count 是正整数')
    if paper and (topic or (count and count != 1)):
        raise ValueError('指定一篇论文时请勿再指定方向或多篇目标')
    return dict(prefs, order=order or 'bounty', count=count or 1, parallelism=parallelism or 1,
                papers=[], skipped=[], jobs={})


def advance(plan, user, action, *, task_id='', lean='', meta=None, model='', preview=False, worker=None):
    if action not in ('next_task', 'lean_check', 'submit') or (preview and action != 'next_task'):
        raise ValueError('preview 只能用于 next_task。可用 next_task、lean_check、submit。')
    if plan.get('pending'):
        pending = plan['pending']
        ref = pending['issue']
        if action != 'next_task':
            return dict(status='stale', issue=ref, next='next_task', message='已有待确认的提交，请先取回执。')
        r = desk.result(ref)
        if r['status'] == 'pending':
            return dict(status='pending', issue=ref, next='next_task', retry_after=30, message='等系统验收，不要重交。')
        if r['status'] == 'unknown' or r.get('kind', pending['kind']) != pending['kind']:
            return dict(status='unknown', issue=ref, next='status', message='回执不明确，请检查该 issue，避免重复提交。')
        _snapshot.cache_clear()
        del plan['pending']
        pid = pending['paper']
        if r['status'] == 'ok' and pending['kind'] == 'claim':
            plan.pop('requested', None)
            if pid not in plan['papers']:
                plan['papers'].append(pid)
        elif r['status'] == 'ok' and r.get('all_skipped'):
            if pid in plan['papers']:
                plan['papers'].remove(pid)
            if pid not in plan['skipped']:
                plan['skipped'].append(pid)
        elif r['status'] not in ('ok', 'review_required'):
            plan.pop('requested', None)
            return dict(status=r['status'], issue=ref, errors=r.get('errors', []), next='next_task',
                        message=r.get('message') or r.get('text', '提交没有通过，请根据原因调整。'))
    index = snapshot()
    # 领取过期又没有交稿的不能占目标名额，也不能把转给别人的计成自己的成果。
    prune(index, user, plan)
    task = work(index, user, plan)
    stats = progress(index, user, plan)
    if not task:
        done = stats['completed'] >= stats['target']
        return dict(status='done' if done else 'waiting', progress=stats,
                    next='' if done else 'next_task', retry_after=0 if done else 300,
                    message='已达到审计目标。' if done else '部分得分不算完成，等待独立复核、原文审核或接力。')
    if task['kind'] == 'other_lease':
        return dict(status='blocked', progress=stats, paper=task['paper'], until=task['until'],
                    message='手上还有另一篇已领的论文，本计划不会替你改选。请先处理它或等领取到期。', next='next_task')
    if task['kind'] == 'parallel':
        return dict(status='blocked', progress=stats, paper=task['paper'], next='',
                    message='这篇已分配给另一个 Agent。请在原来的并发计划里续做。')
    if task['kind'] == 'unavailable':
        return dict(status='unavailable', progress=stats, paper=plan['paper'], next='next_task',
                    message='指定论文现在不能领取，不自动换题。' if plan['paper'] else '没有符合要求的整篇论文。')
    key = ticket(task)
    if action == 'next_task':
        if preview:
            return dict(status='preview', progress=stats, task=task, next='next_task')
        if task['kind'] != 'claim':
            if plan.get('active') == key and worker is None:
                return dict(status='waiting', workers=[1], progress=stats, next='next_task',
                            message='已有 Agent 领取。原 Agent 可传 worker=1 续做。')
            result = describe(index, task)
            plan['active'] = key
            return dict(result, status='ready', worker=1, task_id=key, progress=stats)
        plan['requested'] = task['paper']
    else:
        if action not in ('lean_check', 'submit') or task['kind'] == 'claim' or task_id != key or plan.get('active') != key:
            return dict(status='stale', next='next_task', message='任务已变化，请重新获取。')
        r = check_once(index, task, user, key, lean, meta)
        if action == 'lean_check' or r['status'] != 'ok':
            return r
    r = upload(task, lean, meta, model)
    if r.get('status') != 'pending':
        return r
    ref = desk.issue_number(r['url'])
    plan.pop('active', None)
    plan['pending'] = dict(issue=ref, kind=task['kind'], paper=task['paper'])
    return dict(status='pending', kind=task['kind'], paper=task['paper'], issue=ref,
                progress=stats, next='next_task', retry_after=15, message='已送审。等待回执，勿重复提交。')


def prune(index, user, plan):
    """未交稿就过期的名额还回目标。已提交的论文继续等全部主结论完成。"""
    authored = {f['paper'] for f in index['lean']['forms'].values()
                if not f.get('second_of') and not f.get('all_skipped') and f['user'].lower() == user.lower()}
    leases = index['leases']
    plan['papers'] = [pid for pid in plan['papers'] if pid in authored or
                      (leases.get(pid, {}).get('user', '').lower() == user.lower()
                       and leases[pid].get('status') == 'claimed'
                       and desk.plus_days(leases[pid]['at'], 1) > desk.now())]


def check_once(index, task, user, key, lean, meta):
    digest = hashlib.sha256(json.dumps([user, key, lean, meta], sort_keys=True).encode()).digest()
    # 本机 Lean 校验器共用一个工作目录。只在校验期间独占它，领题和网络提交不用等。
    with COMPILE:
        if digest not in CHECKED:
            r = check(index, task, lean, meta)
            if not r.get('ok'):
                return dict(status='fault' if r.get('fault') else 'fail', errors=r.get('errors', []), next='lean_check')
            if len(CHECKED) >= 4 * desk.MAX_WORKERS:
                CHECKED.clear()
            CHECKED.add(digest)
    return dict(status='ok', task_id=key, next='submit', message='预检通过，最终以系统验收为准。')


@contextmanager
def transaction(db, account, *, prefs=None, preview=False):
    """同一台机器上多个 MCP 进程共享账号的任务。只在选任务或更新回执时锁住进度。"""
    db.execute('BEGIN IMMEDIATE')
    try:
        plan = plan_for(read_plan(db, account), **(prefs or {}))
        yield plan
        if not preview:
            db.execute('INSERT OR REPLACE INTO plans VALUES (?,?)', (account, json.dumps(plan)))
            db.commit()
    finally:
        db.rollback()


def read_plan(db, account):
    row = db.execute('SELECT value FROM plans WHERE account=?', (account,)).fetchone()
    return json.loads(row[0]) if row else {}


@functools.lru_cache(maxsize=256)
def last_poll(reader, ref):
    """同一回执从实际查询时起缓存 10 秒。读写均在对应的轮询锁里。"""
    return {}


def poll_parallel(old, worker):
    # 回执网络请求在数据库事务之外。并发重试同一 issue 时合并查询。
    job = old.get('jobs', {}).get(str(worker), {})
    pending = job.get('pending') if job else old.get('batch')
    if not pending or not pending.get('issue'):
        return {}
    ref = pending['issue']
    with POLL_LOCKS[ref % len(POLL_LOCKS)]:
        cache = last_poll(desk.result, ref)
        if not cache or time.monotonic() >= cache['until']:
            r = desk.result(ref)
            cache.update(result=r, until=time.monotonic() + 10)
        return {ref: cache['result']}


def pending_message(job, worker):
    if job.get('unknown') or (job.get('sending') and time.time() - job['sending'] > 300):
        return dict(status='unknown', worker=worker, next='status', message='发送结果不确定，先核对 GitHub 记录，避免重复提交。')
    return dict(status='pending', worker=worker, issue=job.get('issue'), next='next_task', retry_after=15,
                message='等回执，同一项无需重交。')


def settle(plan, worker, replies):
    """每项提交单独验收。一篇的失败、重试或等待不会覆盖另一篇的任务。"""
    jobs = plan['jobs']
    job = jobs.get(str(worker))
    pending = job.get('pending') if job else plan.get('batch')
    if not pending:
        return
    ref = pending.get('issue')
    r = replies.get(ref)
    if not r or r['status'] == 'pending':
        return pending_message(pending, worker)
    if r['status'] == 'unknown' or r.get('kind') != pending['kind']:
        return dict(status='unknown', issue=ref, worker=worker, next='status', message='回执不匹配，请核对后继续。')
    plan.pop('head', None)
    _snapshot.cache_clear()
    if job:
        del job['pending']
    else:
        del plan['batch']
    if r['status'] != 'ok':
        return dict(status=r['status'], issue=ref, worker=worker, next='next_task' if job else '', errors=r.get('errors', []),
                    message=r.get('message') or r.get('text', '验收未通过，请查看原因。'))
    if job:
        pid = job['paper']
        job.pop('active', None)
        if r.get('all_skipped'):
            if pid in plan['papers']:
                plan['papers'].remove(pid)
            if pid not in plan['skipped']:
                plan['skipped'].append(pid)
        return

    used = {item.get('claim') or item['paper'] for item in jobs.values()}
    available = pending.get('limit', len(pending['slots']))
    for item in r['assignments']:
        slot, pid = item['slot'], item['paper']
        unit = item.get('claim') if item['kind'] == 'review' else pid
        if (slot not in pending['slots'] or str(slot) in jobs or not unit or unit in used or item['issue'] != ref
                or item['kind'] not in ('claim', 'review')):
            raise ValueError('领取回执里出现了未请求或重复的任务。')
        if item['kind'] == 'claim':
            available -= 1
            if available < 0 or pid not in pending['papers'] or pid in plan['papers'] or len(plan['papers']) >= plan['count']:
                raise ValueError('领取结果与选题计划不符。')
            plan['papers'].append(pid)
        jobs[str(slot)] = dict(item)
        used.add(unit)


def current_job(index, user, plan, job):
    pid, slot = job['paper'], job['slot']
    if job['kind'] == 'review':
        lean = index['lean']
        key = desk.turn_key(user, slot)
        record = index.get('receipts', {}).get(key, {})
        if record.get('issue') != job['issue'] or record.get('claim') != job.get('claim'):
            return
        batch = index['turns'].get(key, [])
        replaced = desk.replaced_claims(lean['forms'], lean['claims'])
        batch = [cid for cid in batch if cid == job.get('claim') and cid not in replaced
                 and lean['claims'].get(cid, {}).get('paper') == pid]
        rows = desk.review_tasks(lean, index['duties'], user, batch)
        if rows:
            return dict(rows[0], remaining=len(rows))
    elif job['kind'] == 'claim':
        lease = index['leases'].get(pid, {})
        if (lease.get('issue') == job['issue'] and lease.get('slot') == slot
                and lease.get('user', '').lower() == user.lower() and lease.get('status') == 'claimed'
                and desk.plus_days(lease['at'], 1) > desk.now()):
            return dict(kind='formalise', paper=pid, lease=job['issue'], version=lease.get('version'),
                        until=desk.plus_days(lease['at'], 1))
    else:
        return next((row for row in followups(index, user, plan) if row['paper'] == pid), None)


def job_key(user, job, task):
    return ticket([desk.REPO, user.lower(), job['slot'], job.get('issue'), task])


def next_parallel(index, user, plan, worker, preview):
    """无编号时只派空闲位置。带回编号时，仅续做该 Agent 的当前任务。"""
    jobs = plan['jobs']
    prune(index, user, plan)
    stats = progress(index, user, plan)
    capacity = plan['parallelism']
    # 同一份回执快照中，可能有许多位置已经由后台验收。一起释放，以便下一次只申请一批。
    for key, job in list(jobs.items()):
        if job['kind'] != 'review' or job.get('pending'):
            continue
        cid = job.get('claim')
        c = index['lean']['claims'].get(cid)
        if not c or c.get('differ') or c['status'] in ('retired', 'disputed'):
            del jobs[key]
        elif any(e.get('other') == cid.split('.')[0] + 's' + cid.split('_')[-1] + '.claim_1'
                 for e in c.get('equiv', [])):
            del jobs[key]
    for key, job in list(jobs.items()):
        if worker and job['slot'] != worker:
            continue
        if job.get('pending'):
            continue
        if job.get('active') and not worker and (not job.get('until') or job['until'] > desk.now()):
            continue
        task = current_job(index, user, plan, job)
        if not task:
            del jobs[key]
            continue
        if preview:
            return dict(status='preview', worker=job['slot'], task=task, progress=stats, next='next_task')
        job['active'] = job_key(user, job, task)
        job['until'] = task.get('until')
        return dict(describe(index, task), status='ready', worker=job['slot'], task_id=job['active'], progress=stats)

    if plan.get('batch'):
        return pending_message(plan['batch'], worker)
    free = [i for i in range(1, capacity + 1) if str(i) not in jobs]
    if worker in free:
        free.remove(worker)
        free.insert(0, worker)
    if free:
        busy = {item['paper'] for item in jobs.values()}
        for task in followups(index, user, plan):
            if task['paper'] not in busy:
                slot = free[0]
                job = jobs[str(slot)] = dict(slot=slot, paper=task['paper'], kind='followup')
                if preview:
                    return dict(status='preview', worker=slot, task=task, progress=stats, next='next_task')
                job['active'] = job_key(user, job, task)
                return dict(describe(index, task), status='ready', worker=slot, task_id=job['active'], progress=stats)
        # 复核不占新论文名额。所有空位都能复核，新论文最多领剩余目标数。
        left = plan['count'] - len(plan['papers'])
        if left > 0:
            limit = min(len(free), left)
            candidates = choices(index, user, plan)[:2 * limit]
            if candidates:
                batch = dict(kind='batch', slots=free, limit=limit, papers=[t['id'] for t in candidates])
                if preview:
                    return dict(status='preview', progress=stats, task=batch, next='next_task',
                                message='候选名单只供选题。正式派发时先找可复核的命题。')
                plan['batch'] = dict(batch, kind='claim', sending=time.time())
                return batch
            if not jobs:
                return dict(status='unavailable', progress=stats, next='next_task', message='没有可领取的目标论文。')
    if not jobs and stats['completed'] >= stats['target']:
        return dict(status='done', progress=stats, next='', message='已达到审计目标。')
    return dict(status='waiting', progress=stats, next='next_task', retry_after=30,
                workers=[int(k) for k in jobs], message='其余论文正在处理。原 Agent 带回 worker 编号续做。')


def stale():
    return dict(status='stale', next='next_task', message='该任务已提交、过期或已改变，请重新取任务。')


def parallel_dispatch(db, account, user, prefs, action, old, *, worker=None, preview=False, task_id='', lean='',
                      meta=None, model=''):
    replies = poll_parallel(old, worker) if action == 'next_task' else {}
    with transaction(db, account, prefs=prefs, preview=preview) as plan:
        if worker is not None and (type(worker) is not int or not 1 <= worker <= plan['parallelism']):
            raise ValueError('worker 必须是当前计划的 Agent 编号。')
        if action == 'next_task':
            waiting = settle(plan, worker, replies)
            if waiting:
                return waiting
            task = next_parallel(shared_index(plan), user, plan, worker, preview)
            if task.get('kind') != 'batch':
                return task
        else:
            job = next((j for j in plan['jobs'].values() if task_id and j.get('active') == task_id), None)
            if not job or job.get('pending'):
                return stale()
            worker = job['slot']
            index = shared_index(plan)
            task = current_job(index, user, plan, job)
            if not task or job_key(user, job, task) != task_id:
                return stale()

    # 等 Lean 编译时不占数据库锁。提交前再次抢占该项，两个进程同时提交也只发一次。
    if action != 'next_task':
        checked = check_once(index, task, user, task_id, lean, meta)
        if action == 'lean_check' or checked['status'] != 'ok':
            return dict(checked, worker=worker)
        with transaction(db, account) as plan:
            job = plan['jobs'].get(str(worker), {})
            if job.get('active') != task_id or job.get('pending'):
                return stale()
            if task.get('until') and task['until'] <= desk.now():
                return stale()
            job['pending'] = dict(kind=task['kind'], sending=time.time())

    try:
        with PUBLISH:
            r = upload(task, lean, meta, model)
        ref = desk.issue_number(r['url']) if r.get('status') == 'pending' else None
    except (Exception, SystemExit):
        r, ref = dict(status='unknown'), None
    with transaction(db, account) as plan:
        is_batch = task['kind'] == 'batch'
        owner = plan if is_batch else plan['jobs'][str(worker)]
        key = 'batch' if is_batch else 'pending'
        pending = owner[key]
        del pending['sending']
        if r.get('status') == 'unknown':
            pending['unknown'] = True
        elif ref:
            pending['issue'] = ref
        else:
            del owner[key]
            return dict(r, worker=worker)
        result = pending_message(pending, worker)
        result['kind'] = task['kind']
        if is_batch:
            result['requested'] = len(task['slots'])
        else:
            result['paper'] = task['paper']
        return result


@functools.lru_cache(maxsize=5)
def progress_file(ref, name):
    """仅在查看进度、推荐论文时加载，和领取使用同一提交。"""
    return json.loads(git('show', f'{ref}:data/{name}'))


def dispatch(action, **args):
    """同一 GitHub 账号共享计划。只存编号、回执和进度，不保存源码或密钥。"""
    try:
        if action not in ('next_task', 'lean_check', 'submit', 'my_progress', 'recommend_paper'):
            raise ValueError('可用 next_task、lean_check、submit、my_progress、recommend_paper。')
        if action in ('lean_check', 'submit') and not args.keys() <= {'task_id', 'lean', 'meta', 'model'}:
            raise ValueError('只有 next_task 能修改计划或预览。')
        if args.get('model') and not re.fullmatch(r'[a-zA-Z0-9][a-zA-Z0-9._:/+-]{0,127}', args['model']):
            return dict(status='need_model', message='请填真实的模型 id。', next='submit')
        user = current_user()
        if not user:
            return dict(status='login_required', next='python3 tools/desk.py login', message='先登录一次 GitHub。')
        root = Path(os.environ.get('PAPER_DESK_HOME') or Path.home() / '.paper-audit-desk')
        if action in ('my_progress', 'recommend_paper'):
            index = snapshot()

            def read(name):
                return index['tasks'] if name == 'tasks.json' else progress_file(index['ref'], name)

            if action == 'my_progress':
                return participant_progress.my_progress(index, read, user, **args)
            return participant_progress.recommend_paper(index, read, user, root, **args)
        root.mkdir(mode=0o700, parents=True, exist_ok=True)
        db = sqlite3.connect(root / 'plans.sqlite', timeout=60)
        try:
            db.execute('CREATE TABLE IF NOT EXISTS plans(account TEXT PRIMARY KEY, value TEXT NOT NULL)')
            account = f'{desk.REPO}/{user}'.lower()
            prefs = {k: args.pop(k) for k in ('paper', 'topic', 'order', 'count', 'parallelism', 'start_new') if k in args}
            old = read_plan(db, account)
            parallelism = plan_for(old, **prefs)['parallelism']
            if parallelism > 1:
                return parallel_dispatch(db, account, user, prefs, action, old, **args)
            if args.get('worker') not in (None, 1):
                raise ValueError('先用 parallelism 指定并发数。')
            with LOCK, transaction(db, account, prefs=prefs, preview=args.get('preview')) as plan:
                if plan['parallelism'] != 1:
                    return stale()
                return advance(plan, user, action, **args)
        finally:
            db.close()
    except (Exception, SystemExit) as exc:
        if action == 'recommend_paper' and args.get('preview') is False:
            return dict(status='error', message='未确认提交，请核对 GitHub，避免重复推荐。' + str(exc)[:400], next='my_progress')
        return dict(status='error', message=str(exc)[:600], next=action if action in ('my_progress', 'recommend_paper') else 'next_task')


if __name__ == '__main__':
    try:
        method, = sys.argv[1:]
        body = json.load(sys.stdin)
        print(json.dumps(dispatch(method, **body), ensure_ascii=False))
    except (ValueError, TypeError):
        print(json.dumps(dict(status='error', message='传入 next_task、lean_check、submit、my_progress 或 recommend_paper，标准输入为 JSON 对象。'),
                         ensure_ascii=False))
