"""审计台的 Lean 流程（见 docs/LEAN_PROCESS.md）。状态在 data/lean.json，形式化在 lean/Audit/，通过的证明在 lean/Sub/。

issue 标题                                  做什么
  formalise <arXiv 编号>                    交一份形式化：```json 元数据 + ```lean 文件，每条结论一个 def claim_k : Prop
  review A<n>                               审核别人的形式化：逐条按清单判 ok / problem；ok 即冻结
  prove A<n>.claim_k / refute A<n>.claim_k  对冻结的命题交 Lean 证明或证伪（theorem solution），最先通过的算数
  equiv A<n>.claim_k A<m>.claim_j           证明两份独立形式化等价（theorem solution : … ↔ …）
  misformal A<n>.claim_k                    报告冻结命题形式化写错了（维护者 /retire 后该条作废）
维护者在全部跳过的 formalise issue 下评论 /unformalisable（确认移出待领池）；在上述 issue 下评论：/retire（作废这条命题）、/misprint 或 /substantive（证伪属于笔误还是实质性问题）、
/checked（已另用 Python 重算反例、核对 arXiv 最新版：补齐 L2，进展示厅）。

  python3 tools/lean_desk.py check <dir>    无权限 job：编译检查（formalise/prove/refute/equiv），结果写 <dir>/verdict.json
  python3 tools/lean_desk.py record <dir>   有写权限的 job：按检查结果更新状态
  python3 tools/lean_desk.py review | misformal | maintain
"""
import hashlib, json, os, re, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import lean_check  # noqa: E402

STATE = 'lean.json'
CHECKLIST = {
    'quantifiers': '量词的顺序和范围与原文一致',
    'bounds': '严格 / 非严格不等号、边界与原文一致',
    'hypotheses': '假设齐全，蕴含方向没有反',
    'conventions': '论文的全局约定、记号、默认条件都带上了',
    'definitions': '定义没有读错（下标、归一化、符号指什么）',
    'satisfiable': '前提能被满足，命题不是空洞成立',
    'junk_values': '没有落进除以 0、自然数减法、sInf ∅ 之类的默认值陷阱',
}
CLAIM = r'A(\d+)\.(claim_\d+)'
TITLES = [
    ('formalise', re.compile(rf'^formalise\s+({ci.ARXIV_ID})(?:v\d+)?\b')),
    ('review', re.compile(r'^review\s+A(\d+)\s*$')),
    ('prove', re.compile(rf'^prove\s+{CLAIM}\s*$')),
    ('refute', re.compile(rf'^refute\s+{CLAIM}\s*$')),
    ('equiv', re.compile(rf'^equiv\s+{CLAIM}\s+{CLAIM}\s*$')),
    ('misformal', re.compile(rf'^misformal\s+{CLAIM}\s*$')),
]
OPEN = ('pending', 'disputed', 'frozen', 'proved', 'refuted')   # 没作废的


def reply(text, status, **extra):
    """机器人回复：正文给人看，末尾一行隐藏的 JSON 给 Agent 看（desk.py status 读它）。
    status：ok 已记录 · fail 没通过检查 · fault 检查出错（不算提交者的错，可重交）· rejected 格式或条件不符，没有记录。"""
    kind, _ = parse_title(ci.issue()['title'])
    data = dict(kind=kind, status=status, **extra)
    ci.say(f'{text}\n\n<!-- desk-result {json.dumps(data, ensure_ascii=False)} -->', quiet=status == 'ok')


def parse_title(title):
    for kind, pattern in TITLES:
        m = pattern.match(title.strip())
        if m:
            return kind, ((ci.norm_id(m.group(1)),) if kind == 'formalise' else m.groups())
    return None, ()


def state():
    s = ci.load(STATE, {})
    s.setdefault('forms', {})
    s.setdefault('claims', {})
    return s


def lean_text(body, user, fetch=None):
    """提交里的 Lean 文件：```lean 代码块；放不下时用附件或自己 Gist 里的 .lean 文件。
    GitHub 不收 .lean 附件，要改名成 x.lean.txt 或 x.lean.json；有这样的附件时以附件为准。"""
    fetch = fetch or ci._fetch_text
    a = [u for u in ci.ATTACHMENT.findall(body) if ci.is_lean_attachment(u)]
    if a:
        return fetch(a[0])
    m = re.search(r'```lean4?\s*\n(.*?)\n```', body, re.S)
    if m:
        return m.group(1)
    g = ci.GIST.search(body)
    if g:
        if g.group(1).lower() != (user or '').lower():
            raise ValueError('Gist 要放在你自己的账号下')
        meta = json.loads(fetch(f'https://api.github.com/gists/{g.group(2)}'))
        files = [f for f in meta.get('files', {}).values() if f.get('filename', '').endswith('.lean')]
        if files:
            f = files[0]
            return fetch(f['raw_url']) if f.get('truncated') or not f.get('content') else f['content']
    raise ValueError('提交里没有 ```lean 代码块，也没有 .lean.txt / .lean.json 附件或 Gist')


def form_meta(body, user):
    d = json.loads(ci.submission_text(body, user))
    claims, skipped = d.get('claims', []), d.get('skipped', [])
    if not isinstance(claims, list) or not isinstance(skipped, list):
        raise ValueError('JSON 里的 claims 和 skipped 都要是列表')
    if not claims and not skipped:
        raise ValueError('JSON 里要有 claims 列表；一条都写不出时，在 skipped 里逐条写明原因')
    for k in skipped:
        if not isinstance(k, dict) or not k.get('label') or not str(k.get('why', '')).strip():
            raise ValueError('skipped 里每条都要有 label（论文里的编号）和 why（写不出的原因）')
    names = [c.get('name') for c in claims]
    if any(not isinstance(n, str) or not re.fullmatch(r'claim_\d+', n) for n in names) or len(set(names)) != len(names):
        raise ValueError('每条要有不重复的 name：claim_1、claim_2 …')
    for c in claims:
        if not c.get('label') or not c.get('original'):
            raise ValueError(f'{c.get("name")} 缺少 label（论文里的编号）或 original（原文）')
    if not re.fullmatch(r'v\d+', str(d.get('version', ''))):
        raise ValueError('JSON 里要写形式化依据的 arXiv 版本，例如 "version": "v2"（用最新版）')
    d['claims'], d['skipped'] = claims, skipped
    return d


def submission_src(kind, it):
    """提交的 Lean 文件。全部跳过的形式化（claims 为空）不用交 Lean 文件，返回空串。"""
    if kind == 'formalise' and not form_meta(it['body'], it['user'])['claims']:
        return ''
    return lean_text(it['body'], it['user'])


def digest(body, src):
    """检查时和记录时各算一次：issue 正文或 Gist 在两步之间被改过，就不记录。"""
    return hashlib.sha256((body + '\0' + src).encode('utf-8')).hexdigest()


def goal_of(kind, groups):
    if kind == 'equiv':
        a, b = f'A{groups[0]}.{groups[1]}', f'A{groups[2]}.{groups[3]}'
        return f'Audit.{a} ↔ Audit.{b}', [a, b]
    c = f'A{groups[0]}.{groups[1]}'
    return (f'¬ Audit.{c}' if kind == 'refute' else f'Audit.{c}'), [c]


def review_gate(user, s, paper=''):
    """先审再交（ci.REVIEW_FREE）：等审核的形式化太多、又有别人的可审时，拒收新的形式化。返回问题或 None。
    给别人已证伪的命题写独立第二版不受限制（那是离 Lean 确认最近的一步）。"""
    me = (user or '').lower()
    if paper and any(c.get('paper') == paper and c.get('status') == 'refuted' and c.get('user', '').lower() != me
                     for c in s['claims'].values()):
        return None
    waiting, reviewable, reviews = set(), set(), set()
    for c in s['claims'].values():
        mine = c.get('user', '').lower() == me
        if c.get('status') == 'pending':
            (waiting if mine else reviewable).add(c['form'])
        for r in c.get('reviews') or []:
            if r.get('user', '').lower() == me:
                reviews.add(r.get('issue'))
    allowed = ci.REVIEW_FREE + len(reviews)
    if reviewable and len(waiting) >= allowed:
        return (f'你有 {len(waiting)} 份形式化在等审核，已经到上限 {allowed} 份（{ci.REVIEW_FREE} 份 + 你做过的 {len(reviews)} 次审核）。'
                f'先审一份别人的形式化再交：python3 desk.py todo 第 ① 类，python3 desk.py review A<n> review.json。'
                f'审一份就能多交一份，审核每份 {ci.LEAN_POINTS["review"]} 分。')
    return None


def precheck(kind, groups, user, s):
    """按当前状态判断这份提交能不能收（检查前、记录前各做一次：两次之间别人可能先交了）。返回问题或 None。"""
    if kind == 'formalise':
        return review_gate(user, s, groups[0])
    goal, ids = goal_of(kind, groups)
    for i in ids:
        if i not in s['claims']:
            return f'没有 {i} 这条命题'
    c = s['claims'][ids[0]]
    if kind in ('prove', 'refute'):
        if c['status'] in ('proved', 'refuted'):
            return f'{ids[0]} 已经被{"证明" if c["status"] == "proved" else "证伪"}了（issue #{c["result"]["issue"]}）'
        if c['status'] != 'frozen':
            return f'{ids[0]} 还没冻结（现在是 {c["status"]}），先要有人审核通过'
    if kind == 'equiv':
        d = s['claims'][ids[1]]
        if c['form'] == d['form']:
            return '两条命题来自同一份形式化，不算独立'
        if c['paper'] != d['paper']:
            return '两条命题不是同一篇论文的'
        if c['status'] == 'retired' or d['status'] == 'retired':
            return '其中一条已经作废'
        if any(e['other'] == ids[1] for e in c.get('equiv', [])):
            return '这两条的等价已经证过了'
    return None


# ---- 无权限 job：编译检查 ----
def check(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    res = dict(kind=kind, ok=False, fault=False, errors=[])
    src = None
    try:
        src = submission_src(kind, it)
        s = state()
        problem = precheck(kind, groups, it['user'], s)
        if problem:
            res.update(errors=[problem], rejected=True)   # 条件不符（没冻结、已被证明等），不是 Lean 没通过
        elif kind == 'formalise':
            meta = form_meta(it['body'], it['user'])
            if not meta['claims']:
                res.update(ok=True)   # 全部跳过：没有命题要编译
            else:
                res.update(lean_check.check_formalisation(it['number'], src, [c['name'] for c in meta['claims']]))
        elif kind in ('prove', 'refute', 'equiv'):
            goal, ids = goal_of(kind, groups)
            mods = sorted({f'Audit.{i.split(".")[0]}' for i in ids})
            res.update(lean_check.check_solution(it['number'], goal, src, mods), goal=goal)
        else:
            res['errors'] = ['这类 issue 不需要编译检查']
    except Exception as e:  # noqa: BLE001  提交格式问题都回复给提交者
        res['errors'] = [str(e)[:500]]
    res.pop('source', None)  # 正文由记录 job 自己从 issue 重新取，不信任这里的产物
    if src is not None:
        res['sha256'] = digest(it['body'], src)
    (out / 'verdict.json').write_text(json.dumps(res, ensure_ascii=False), encoding='utf-8')


# ---- 有写权限的 job ----
def record(out):
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    f = Path(out) / 'verdict.json'
    v = json.loads(f.read_text(encoding='utf-8')) if f.exists() else dict(ok=False, fault=True, errors=['检查的 job 没有完成'])
    s = state()
    if not v.get('ok'):
        why = '\n'.join(f'- {e}' for e in v.get('errors') or ['未知错误'])
        if v.get('fault'):
            reply(f'检查出错（超时或机器问题），不算你的问题，也不扣分。可以过一会儿重新开同样的 issue。\n\n{why}',
                  'fault', errors=v.get('errors') or [])
        else:
            reply(f'没有通过 Lean 检查：\n\n{why}\n\n改好后重新开一个 issue。', 'rejected' if v.get('rejected') else 'fail',
                  errors=v.get('errors') or [])
        return
    problem = precheck(kind, groups, it['user'], s)
    if problem:
        reply(f'Lean 检查通过，但没有记录：{problem}', 'rejected', errors=[problem])
        return
    src = submission_src(kind, it)
    if digest(it['body'], src) != v.get('sha256'):
        reply('issue 正文或 Gist 在检查之后被改过，没有记录。请重新开一个 issue。', 'rejected', errors=['正文在检查之后被改过'])
        return
    imports, body = lean_check.split_imports(src)
    n = it['number']
    if kind == 'formalise' and not form_meta(it['body'], it['user'])['claims']:
        record_all_skipped(it, groups[0], form_meta(it['body'], it['user']), s)
    elif kind == 'formalise':
        meta = form_meta(it['body'], it['user'])
        fid = f'A{n}'
        lean_check.module_path(f'Audit.{fid}').parent.mkdir(parents=True, exist_ok=True)
        lean_check.module_path(f'Audit.{fid}').write_text(lean_check.wrap(f'Audit.{fid}', imports, body), encoding='utf-8')
        s['forms'][fid] = dict(id=fid, paper=groups[0], user=it['user'], issue=n, at=ci.now(), version=meta['version'],
                               skipped=meta.get('skipped', []))
        clear_skip_flag(groups[0])
        for c in meta['claims']:
            s['claims'][f'{fid}.{c["name"]}'] = dict(
                id=f'{fid}.{c["name"]}', form=fid, paper=groups[0], user=it['user'], label=c['label'],
                original=str(c['original'])[:4000], plain=str(c.get('plain', ''))[:2000], status='pending',
                reviews=[], equiv=[], reports=[], result=None)
        names = '、'.join(f'`{fid}.{c["name"]}`（{c["label"]}）' for c in meta['claims'])
        reply(f'形式化通过 Lean 检查，编号 **{fid}**，共 {len(meta["claims"])} 条：{names}。\n\n'
               f'下一步：请另一位参与者开 `review {fid}` 按清单审核；审核通过的命题会冻结，之后任何人都可以交 Lean 证明或证伪。'
               f'也欢迎别人独立再形式化一遍，然后用 `equiv` 证明两版等价。',
              'ok', id=fid, claims=[f'{fid}.{c["name"]}' for c in meta['claims']])
    else:
        goal, ids = goal_of(kind, groups)
        lean_check.module_path(f'Sub.S{n}').parent.mkdir(parents=True, exist_ok=True)
        mods = sorted({f'Audit.{i.split(".")[0]}' for i in ids})
        lean_check.module_path(f'Sub.S{n}').write_text(
            lean_check.wrap(f'Sub.S{n}', list(dict.fromkeys(imports + mods)), body), encoding='utf-8')
        c = s['claims'][ids[0]]
        if kind in ('prove', 'refute'):
            c['status'] = 'proved' if kind == 'prove' else 'refuted'
            c['result'] = dict(kind=kind, user=it['user'], issue=n, at=ci.now(), module=f'Sub.S{n}')
            if kind == 'refute':
                c['severity'] = '实质性'
                reply(f'Lean 证伪通过：`{ids[0]}`（{c["label"]}）不成立，内核核对了 `solution : {goal}`，只用标准公理。\n\n'
                       + ('这条已经有另一人独立形式化并证明等价。维护者另用 Python 重算反例、核对 arXiv 最新版后，记为 **Lean 确认**。'
                          if confirmed(c, s) else
                          '要记为 **Lean 确认**，还需要另一位参与者独立形式化这条结论并用 `equiv` 证明两版等价，'
                          '再由维护者另用 Python 重算反例、核对 arXiv 最新版。')
                       + '\n\n这只说明论文里这条结论按冻结的形式化是错的；是否属于笔误、作者本意如何，还要人工核实。',
                      'ok', claims=ids, module=f'Sub.S{n}')
            else:
                reply(f'Lean 证明通过：`{ids[0]}`（{c["label"]}）成立。', 'ok', claims=ids, module=f'Sub.S{n}')
        else:
            d = s['claims'][ids[1]]
            c['equiv'].append(dict(other=ids[1], user=it['user'], issue=n))
            d['equiv'].append(dict(other=ids[0], user=it['user'], issue=n))
            reply(f'等价证明通过：`{ids[0]}` ↔ `{ids[1]}`。' + ('两份形式化出自不同的人，算独立的双人形式化。'
                                                             if c['user'] != d['user'] else '但两份形式化是同一个人写的，不算独立。'),
                  'ok', claims=ids, module=f'Sub.S{n}', independent=c['user'] != d['user'])
    ci.save(STATE, s)
    sync(s)


def record_all_skipped(it, paper, meta, s):
    """一条结论都写不出（例如 Mathlib 缺关键定义）：记下每条的原因。这不是审计结论，也不计分。
    和审计标准一样要两个人：第一人全部跳过，论文在待领池里标上 skip_reports、排到最后、默认不列出；
    另一人独立也全部跳过，或维护者在 issue 下评论 /unformalisable，才移出待领池。
    之后有人写出命题，标记就清掉；已移出的论文可以用 add 推荐回来。"""
    n = it['number']
    fid = f'A{n}'
    s['forms'][fid] = dict(id=fid, paper=paper, user=it['user'], issue=n, at=ci.now(), version=meta['version'],
                           skipped=meta['skipped'], all_skipped=True)
    tasks = ci.load('tasks.json', [])
    t = next((x for x in tasks if x['id'] == paper), None)
    why = '\n'.join(f'- {k["label"]}：{str(k["why"]).strip()[:300]}' for k in meta['skipped'])
    head = f'已记录 **{fid}**：{paper} 的 {len(meta["skipped"])} 条结论都写不成忠实的 Lean 命题，原因如下。\n\n{why}\n\n'
    tail = ('这只是“暂时没法形式化”的记录，不是审计结论，也不计分。觉得理由不成立，可以交一份写出命题的 `formalise`。')
    if t is None:
        return reply(head + '这篇本来就不在待领池里。' + tail, 'ok', id=fid, claims=[], all_skipped=True, pool='absent')
    reports = t.setdefault('skip_reports', [])
    if not any(r['user'].lower() == it['user'].lower() for r in reports):
        reports.append(dict(user=it['user'], issue=n, form=fid))
    if len({r['user'].lower() for r in reports}) >= 2:
        drop_task(paper, tasks)
        return reply(head + '已有两个人各自独立判断这篇暂时没法形式化，已移出待领池。' + tail + f'也可以开 `add {paper}` 把它推荐回来。',
                     'ok', id=fid, claims=[], all_skipped=True, pool='removed')
    ci.save('tasks.json', tasks)
    reply(head + '这篇在待领池里已标上“有人认为暂时没法形式化”，排到最后，默认不再列出。'
          '还要另一位参与者独立判断也全部跳过，或维护者在这里评论 `/unformalisable`，才会移出待领池。' + tail,
          'ok', id=fid, claims=[], all_skipped=True, pool='flagged')


def drop_task(paper, tasks=None):
    """把论文移出待领池并重算计数。返回是否真的移出了。"""
    tasks = ci.load('tasks.json', []) if tasks is None else tasks
    left = [x for x in tasks if x['id'] != paper]
    if len(left) == len(tasks):
        return False
    ci.save('tasks.json', left)
    ci.sync_counts(left)
    return True


def clear_skip_flag(paper):
    """有人写出了命题：撤掉待领池里“暂时没法形式化”的标记。"""
    tasks = ci.load('tasks.json', [])
    for x in tasks:
        if x['id'] == paper and x.pop('skip_reports', None) is not None:
            ci.save('tasks.json', tasks)


def review():
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    s = state()
    fid = f'A{groups[0]}'
    form = s['forms'].get(fid)
    if not form:
        return reply(f'没有形式化 {fid}', 'rejected', errors=[f'没有形式化 {fid}'])
    if form['user'].lower() == it['user'].lower():
        return reply('不能审核自己的形式化', 'rejected', errors=['不能审核自己的形式化'])
    try:
        d = json.loads(ci.submission_text(it['body'], it['user']))
        verdicts = d['claims']
        assert isinstance(verdicts, dict)
    except Exception:  # noqa: BLE001
        return reply('正文要有 ```json 代码块：{"claims": {"claim_1": {"verdict": "ok", "checklist": {...}, "note": "..."}}}',
                     'rejected', errors=['正文没有能读的审核 JSON'])
    lines, touched, result = [], 0, {}
    for name, r in verdicts.items():
        cid = f'{fid}.{name}'
        c = s['claims'].get(cid)
        if not c or not isinstance(r, dict):
            lines.append(f'- `{name}`：没有这条，跳过')
            continue
        if any(x['user'].lower() == it['user'].lower() for x in c['reviews']):
            lines.append(f'- `{name}`：你已经审过，跳过')
            continue
        missing = [k for k in CHECKLIST if (r.get('checklist') or {}).get(k) is not True]
        verdict = r.get('verdict')
        if verdict == 'ok' and missing:
            lines.append(f'- `{name}`：判 ok 但清单没有全部勾上（{", ".join(missing)}），不算数')
            continue
        if verdict not in ('ok', 'problem'):
            lines.append(f'- `{name}`：verdict 只能是 ok 或 problem')
            continue
        if verdict == 'problem' and not r.get('note'):
            lines.append(f'- `{name}`：判 problem 要在 note 里写清楚哪里不对')
            continue
        c['reviews'].append(dict(user=it['user'], issue=it['number'], verdict=verdict, note=str(r.get('note', ''))[:1000],
                                 at=ci.now()))
        touched += 1
        if c['status'] in ('pending', 'disputed'):
            c['status'] = 'frozen' if verdict == 'ok' and c['status'] == 'pending' else 'disputed'
        lines.append(f'- `{name}`：{verdict}，现在 {c["status"]}')
        result[cid] = c['status']
    if not touched:
        return reply('没有记录任何审核：\n' + '\n'.join(lines), 'rejected', errors=lines, claims=result)
    ci.save(STATE, s)
    sync(s)
    reply(f'审核已记录（{touched} 条）：\n' + '\n'.join(lines) +
          '\n\nfrozen = 已冻结，任何人都可以交 `prove` 或 `refute`；disputed = 有人指出问题，形式化者可以改好后重新 `formalise`。',
          'ok', id=fid, claims=result)


def misformal():
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    s = state()
    cid = f'A{groups[0]}.{groups[1]}'
    c = s['claims'].get(cid)
    if not c:
        return reply(f'没有 {cid}', 'rejected', errors=[f'没有 {cid}'])
    if len(it['body'].strip()) < 20:
        return reply('请写清楚形式化哪里和原文不一致（最好附一个很短的 Lean 证明或反例说明它变空洞或变义了）',
                     'rejected', errors=['说明太短'])
    c['reports'].append(dict(user=it['user'], issue=it['number'], at=ci.now(), status='open'))
    ci.save(STATE, s)
    reply(f'已记录对 `{cid}` 的形式化错误报告。维护者核实后会评论 /retire 作废这条命题；作废后报告人加分，'
          f'正确的形式化可以重新 `formalise`。', 'ok', claims=[cid])


def maintain():
    """维护者在 Lean 流程的 issue 下评论 /retire、/misprint、/substantive。"""
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    cmd = os.environ.get('COMMENT', '').strip().split()[0] if os.environ.get('COMMENT', '').strip() else ''
    s = state()
    if kind == 'formalise' and cmd == '/unformalisable':
        f = s['forms'].get(f'A{it["number"]}')
        if not f or not f.get('all_skipped'):
            return ci.say('/unformalisable 只用在已记录的“全部跳过”形式化下')
        gone = drop_task(f['paper'])
        return ci.say(f'维护者确认 {f["paper"]} 暂时没法形式化，' + ('已移出待领池。' if gone else '它已经不在待领池里了。')
                      + f'理由不再成立时，可以开 `add {f["paper"]}` 推荐回来。')
    if kind in ('prove', 'refute', 'misformal') and groups:
        cid = f'A{groups[0]}.{groups[1]}'
    else:
        return ci.say('这条 issue 不对应单条命题')
    c = s['claims'].get(cid)
    if not c:
        return ci.say(f'没有 {cid}')
    if cmd == '/retire':
        c['status'] = 'retired'
        for r in c['reports']:
            if r['issue'] == it['number'] or kind != 'misformal':
                r['status'] = 'accepted'
        msg = f'`{cid}` 已作废（形式化与原文不符）。基于它的证明或证伪不再计分，也不再算作论文的问题。'
    elif cmd == '/checked' and c['status'] == 'refuted' and confirmed(c, s):
        c['checked'] = dict(user=os.environ.get('COMMENTER', ''), at=ci.now())
        msg = (f'`{cid}` 已补齐审计标准 L2 的其余两项（另用 Python 独立重算反例、核对 arXiv 最新版和勘误），'
               f'记为 **Lean 确认**，进入展示厅。仍需人工核实（L3）和联系作者（L4）。')
    elif cmd in ('/misprint', '/substantive') and c['status'] == 'refuted':
        c['severity'] = '笔误' if cmd == '/misprint' else '实质性'
        msg = f'`{cid}` 的证伪记为{c["severity"]}。'
    else:
        return ci.say('可用：/retire（全部跳过的形式化下用 /unformalisable）；对已证伪的命题还可以 /misprint、/substantive；证伪且有独立第二版等价后可以 /checked')
    ci.save(STATE, s)
    sync(s)
    ci.say(msg)


# ---- 判定与计分 ----
def confirmed(c, s):
    """命题已冻结并被 Lean 证伪，且另一人独立写的形式化与它被证明等价（对方那条也没作废）。
    这是审计标准 L2 的第 1、2、3、5 项（第 5 项靠清单审核）；第 4、6 项由维护者做完后评论 /checked，才算 L2。
    计分以这里为准（计分可以早于 L2，见审计标准第 1 节）。"""
    return ci.lean_confirmed(c, s['claims'])


def findings(s, old):
    """展示厅（data/findings.json）：每篇论文一条，取 Lean 确认（confirmed 且 /checked）的命题，实质性优先、最新的在前。
    old 里不是本流程产生的条目（source 不是 desk，即 2026-12 以前的早期结果）原样保留在后面。"""
    best = {}
    for c in s['claims'].values():
        if not (confirmed(c, s) and c.get('checked')):
            continue
        sev = c.get('severity', '实质性')
        prev = best.get(c['paper'])
        if prev and (prev['sev'] == '实质性') >= (sev == '实质性') and prev['at'] >= c['checked'].get('at', ''):
            continue
        best[c['paper']] = dict(paper=c['paper'], sev=sev, title=c['label'], text=c.get('plain') or c.get('original', ''),
                                checks=dict(lean=True, python=True, version=True, human=False, author=False),
                                source='desk', ref=c['id'], issue=c['result']['issue'], at=c['checked'].get('at', ''))
    new = sorted(best.values(), key=lambda f: f['at'], reverse=True)
    return new + [f for f in old if f.get('source') != 'desk' and f['paper'] not in best]


def credits(s, mult=lambda paper: 1):
    """由状态推出 Lean 分明细（source=desk）。规则见 ci.LEAN_POINTS，每次全量重算。"""
    P = ci.LEAN_POINTS
    rows, claims = [], s['claims'].values()
    for f in s['forms'].values():
        mine = [c for c in claims if c['form'] == f['id']]
        if any(c['status'] in ('frozen', 'proved', 'refuted') for c in mine):
            rows.append(dict(user=f['user'], kind='formalise', paper=f['paper'], ref=f['id'], points=P['formalise']))
    # 审核按 issue 计；这次审核判 ok 的命题后来被作废（形式化写错了），这次审核不得分
    reviews, void = {}, set()
    for c in claims:
        for r in c['reviews']:
            reviews[(r['user'], r['issue'])] = c['paper']
            if c['status'] == 'retired' and r.get('verdict') == 'ok':
                void.add((r['user'], r['issue']))
    rows += [dict(user=u, kind='review', paper=p, ref=f'#{i}', points=P['review']) for (u, i), p in reviews.items() if (u, i) not in void]
    best = {}   # 每篇论文、每人在确认问题里只取最高一档
    def award(user, kind, c, m):
        key = (user, c['paper'])
        if key not in best or P[kind] * m > best[key]['points']:
            best[key] = dict(user=user, kind=kind, paper=c['paper'], ref=c['id'], mult=m, points=P[kind] * m)
    for c in claims:
        if c['status'] == 'retired':
            for r in c['reports']:
                if r['status'] == 'accepted':
                    rows.append(dict(user=r['user'], kind='correct', paper=c['paper'], ref=c['id'], points=P['correct']))
            continue
        if c['status'] == 'proved':
            rows.append(dict(user=c['result']['user'], kind='prove', paper=c['paper'], ref=c['id'], points=P['prove']))
        if confirmed(c, s):
            m, minor = mult(c['paper']), c.get('severity', '实质性') != '实质性'
            award(c['result']['user'], 'refute_misprint' if minor else 'refute', c, m)
            seconds = [e for e in c.get('equiv', []) if (d := s['claims'].get(e['other'])) and d['status'] != 'retired'
                       and d['user'].lower() != c['user'].lower()]
            first = min(seconds, key=lambda e: e['issue'])
            award(s['claims'][first['other']]['user'], 'second_misprint' if minor else 'second', c, m)
        for e in c.get('equiv', []):
            if e['other'] > c['id']:   # 每对只算一次
                rows.append(dict(user=e['user'], kind='equiv', paper=c['paper'], ref=f'#{e["issue"]}', points=P['equiv']))
    return rows + list(best.values())


def sync(s):
    """把 desk 来源的 Lean 分写进 data/lean_credits.json，重算贡献榜。"""
    cites = {t['id']: t.get('citations') for t in ci.load('tasks.json', []) + ci.load('papers.json', [])}
    rows = [dict(r, source='desk') for r in credits(s, lambda p: ci.bounty(cites.get(p)))]
    keep = [c for c in ci.load('lean_credits.json', []) if c.get('source') != 'desk']
    ci.save('lean_credits.json', keep + rows)
    ci.save('findings.json', findings(s, ci.load('findings.json', [])))
    queue = ci.lean_queue(ci.load('submissions.json', []), s)
    ci.save('lean_queue.json', queue)
    ci.save('claims.json', ci.mark_leads(ci.load('claims.json', {}), queue))
    ci.save('leaderboard.json', ci.board(ci.load('submissions.json', []), ci.load('tasks.json', [])))


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'check':
        check(sys.argv[2])
    elif cmd == 'record':
        record(sys.argv[2])
    elif cmd in ('review', 'misformal', 'maintain'):
        globals()[cmd]()
    else:
        print(__doc__)
