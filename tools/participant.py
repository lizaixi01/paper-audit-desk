"""参与者的派活循环。命令行与 MCP 共用，不需要常驻服务。stdin 接收一份 JSON，stdout 返回下一步。"""
import functools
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

import desk
import lean_check as lc
import lean_store

ROOT = Path(__file__).resolve().parents[1]
LOCK = threading.Lock()
ORDERS = ('bounty', 'latest', 'standard')
MODULE = re.compile(r'A\d+(?:s\d+)?')
CHECKED = set()


def git(*args):
    p = subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, timeout=90)
    if p.returncode:
        raise RuntimeError('同步主分支失败。请在完整的审计台项目中运行，并检查网络。')
    return p.stdout


def snapshot():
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
                credits=read('lean_credits'))


def choose(index, user, plan):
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

    return max(filter(eligible, index['tasks']), key=rank, default=None)


def work(index, user, plan):
    """顺序固定：系统复核、已领论文、计划内可修订或已冻结的命题、下一篇。"""
    lean, leases = index['lean'], index['leases']
    task_by_id = {t['id']: t for t in index['tasks']}
    batch = index['turns'].get(user.lower(), [])
    if batch:
        removed = desk.replaced_claims(lean['forms'], lean['claims'])
        rows = desk.review_tasks(lean, index['duties'], user, [k for k in batch if k not in removed])
        if rows:
            return dict(rows[0], remaining=len(rows))

    for pid, lease in leases.items():
        if (lease.get('status') == 'claimed' and lease.get('user', '').lower() == user.lower()
                and desk.plus_days(lease['at'], 1) > desk.now()):
            if pid not in plan['papers'] and pid not in plan['skipped'] and (
                    plan['paper'] == pid or plan.get('requested') == pid):
                plan['papers'].append(pid)
            if pid not in plan['papers']:
                return dict(kind='other_lease', paper=pid, until=desk.plus_days(lease['at'], 1))
            return dict(kind='formalise', paper=pid, version=lease.get('version'), lease=lease.get('issue'),
                        until=desk.plus_days(lease['at'], 1))

    todo, _, _ = desk.mine_rows(lean, leases, user)
    for row in todo:
        if row.get('paper') not in plan['papers']:
            continue
        if row['status'] in ('disputed', 'rewrite', 'incomplete'):
            fid = row.get('form') or row['claim'].split('.')[0]
            return dict(kind='formalise', paper=row['paper'], correction=row, version=lean['forms'][fid].get('version'))
        if row['status'] == 'frozen':
            fid = row['claim'].split('.')[0]
            ids = [r['claim'] for r in todo if r['status'] == 'frozen' and r['claim'].startswith(fid + '.')]
            return dict(kind='solve', paper=row['paper'], form=fid, claims=ids)

    if len(plan['papers']) >= plan['count']:
        return None
    candidate = choose(index, user, plan)
    if not candidate:
        return dict(kind='unavailable', paper=plan['paper'])
    return dict(kind='claim', paper=candidate['id'], title=candidate.get('title'), bounty=desk.bounty(candidate),
                topic=candidate.get('topic'))


def progress(index, user, plan):
    audits = {r.get('paper') for r in index['credits']
              if r.get('kind') == 'audit' and r.get('user', '').lower() == user.lower()}
    done = len(audits.intersection(plan['papers']))
    return dict(target=plan['count'], started=len(plan['papers']), completed=done,
                unfinished=len(plan['papers']) - done, skipped=len(plan['skipped']))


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


def describe(index, task):
    """只在同批第二版全部记下后才提供原版。任务编号绑定本次操作，不能拿上次的答案交给下一条。"""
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
    if modules(task):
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


def plan_for(old, *, paper=None, topic=None, order=None, count=None, start_new=False):
    if paper and not desk.paper_ref(paper):
        raise ValueError('请传入有效的 arXiv 编号或 DOI')
    prefs = dict(paper=desk.paper_ref(paper) if paper else None, topic=desk.topic_id(topic) if topic else None,
                 order=order, count=count)
    if old and not start_new:
        if any(v is not None and old[k] != v for k, v in prefs.items()):
            raise ValueError('已有不同的计划。无参数续做，或明确设置 start_new=true 另开计划。')
        return old
    if old.get('pending'):
        raise ValueError('有提交在等待回执，请先无参数调用 next_task')
    if prefs['order'] not in (None, *ORDERS) or (count is not None and (type(count) is not int or count < 1)):
        raise ValueError('order 选 bounty、latest 或 standard，count 是正整数')
    if paper and (topic or (count and count != 1)):
        raise ValueError('指定一篇论文时请勿再指定方向或多篇目标')
    return dict(prefs, order=order or 'bounty', count=count or 1, papers=[], skipped=[])


def advance(plan, user, action, *, task_id='', lean='', meta=None, model='', preview=False):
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
    authored = {f['paper'] for f in index['lean']['forms'].values()
                if not f.get('second_of') and not f.get('all_skipped') and f['user'].lower() == user.lower()}
    plan['papers'] = [pid for pid in plan['papers'] if pid in authored or
                      (index['leases'].get(pid, {}).get('user', '').lower() == user.lower()
                       and index['leases'][pid].get('status') == 'claimed'
                       and desk.plus_days(index['leases'][pid]['at'], 1) > desk.now())]
    task = work(index, user, plan)
    stats = progress(index, user, plan)
    if not task:
        done = stats['completed'] >= stats['target']
        return dict(status='done' if done else 'waiting', progress=stats,
                    next='' if done else 'next_task', retry_after=0 if done else 300,
                    message='已达到审计目标。' if done else '尚未结案，等待独立复核、原文审核或接力。')
    if task['kind'] == 'other_lease':
        return dict(status='blocked', progress=stats, paper=task['paper'], until=task['until'],
                    message='手上还有另一篇已领的论文，本计划不会替你改选。请先处理它或等领取到期。', next='next_task')
    if task['kind'] == 'unavailable':
        return dict(status='unavailable', progress=stats, paper=plan['paper'], next='next_task',
                    message='指定论文现在不能领取，不自动换题。' if plan['paper'] else '没有符合要求的整篇论文。')
    key = ticket(task)
    if action == 'next_task':
        if preview:
            return dict(status='preview', progress=stats, task=task, next='next_task')
        if task['kind'] != 'claim':
            result = describe(index, task)
            plan['active'] = key
            return dict(result, status='ready', task_id=key, progress=stats)
        plan['requested'] = task['paper']
    else:
        if action not in ('lean_check', 'submit') or task['kind'] == 'claim' or task_id != key or plan.get('active') != key:
            return dict(status='stale', next='next_task', message='任务已变化，请重新获取。')
        digest = hashlib.sha256(json.dumps([user, key, lean, meta], sort_keys=True).encode()).digest()
        if digest not in CHECKED:
            r = check(index, task, lean, meta)
            if not r.get('ok'):
                return dict(status='fault' if r.get('fault') else 'fail', errors=r.get('errors', []), next='lean_check')
            CHECKED.clear()
            CHECKED.add(digest)
        if action == 'lean_check':
            return dict(status='ok', task_id=key, next='submit', message='预检通过，最终以系统验收为准。')
    r = upload(task, lean, meta, model)
    if r.get('status') != 'pending':
        return r
    ref = desk.issue_number(r['url'])
    plan.pop('active', None)
    plan['pending'] = dict(issue=ref, kind=task['kind'], paper=task['paper'])
    return dict(status='pending', kind=task['kind'], paper=task['paper'], issue=ref,
                progress=stats, next='next_task', retry_after=15, message='已送审。等待回执，勿重复提交。')


def dispatch(action, **args):
    """进程重启、多个 Agent 同账号共用计划。只存编号和进度，不存源码或任何密钥。"""
    try:
        with LOCK:
            if action != 'next_task' and not args.keys() <= {'task_id', 'lean', 'meta', 'model'}:
                raise ValueError('只有 next_task 能修改计划或预览。')
            user = desk.me()
            if not user:
                return dict(status='login_required', next='python3 tools/desk.py login', message='先登录一次 GitHub。')
            root = Path(os.environ.get('PAPER_DESK_HOME') or Path.home() / '.paper-audit-desk')
            root.mkdir(mode=0o700, parents=True, exist_ok=True)
            db = sqlite3.connect(root / 'plans.sqlite', timeout=60)
            try:
                db.execute('CREATE TABLE IF NOT EXISTS plans(account TEXT PRIMARY KEY, value TEXT NOT NULL)')
                db.execute('BEGIN IMMEDIATE')
                account = f'{desk.REPO}/{user}'.lower()
                row = db.execute('SELECT value FROM plans WHERE account=?', (account,)).fetchone()
                prefs = {k: args.pop(k) for k in ('paper', 'topic', 'order', 'count', 'start_new') if k in args}
                plan = plan_for(json.loads(row[0]) if row else {}, **prefs)
                result = advance(plan, user, action, **args)
                if not args.get('preview'):
                    db.execute('INSERT OR REPLACE INTO plans VALUES (?,?)', (account, json.dumps(plan)))
                    db.commit()
                return result
            finally:
                db.close()
    except (Exception, SystemExit) as exc:
        return dict(status='error', message=str(exc)[:600], next='next_task')


if __name__ == '__main__':
    try:
        method, = sys.argv[1:]
        body = json.load(sys.stdin)
        print(json.dumps(dispatch(method, **body), ensure_ascii=False))
    except (ValueError, TypeError):
        print(json.dumps(dict(status='error', message='传入 next_task、lean_check 或 submit，标准输入为 JSON 对象。'),
                         ensure_ascii=False))
