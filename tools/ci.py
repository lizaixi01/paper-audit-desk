"""GitHub Actions 用的审计台后端（没有服务器，状态都在 data/*.json 里）。
  python3 tools/ci.py claim            领取：读 ISSUE_* 环境变量，写 data/claims.json
  python3 tools/ci.py rerun <dir>      复跑：从提交里取出脚本，在无权限的 job 里逐个运行，结果写 <dir>/rerun.json
  python3 tools/ci.py record <dir>     记录：把提交和复跑结果写进 data/submissions.json
  python3 tools/ci.py review           维护者裁决：评论 /accept 标签列表 或 /reject（只在有争议时需要）
  python3 tools/ci.py expire           过期：超过 LEASE_HOURS 没提交的领取自动释放，并重算全部状态

审核规则（不需要人工）：
  复跑和提交不一致 → 退回，不计分，可以改了再交。
  复跑一致、没有 fail → 自动通过，1 分。
  有 fail → 这篇论文重新开放为「交叉复核」：另一个人领取，按原文独立重写脚本，对这些结论给出 pass/fail。
            两个不同的人都判 fail 的结论自动确认，严重程度取两人里较轻的一档，两人都按这一档计分。
            每篇最多 MAX_AUDITORS 人；满员后仍只有一人判 fail 的结论不确认（宁可漏报）。
所有命令把要回复给用户的话写到 comment.md。"""
import ast, json, os, re, subprocess, sys, time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
LEASE_HOURS = 24
MAX_CLAIMS = 3
MAX_AUDITORS = 3
POINTS = {'实质性': 10, '轻微': 3, '笔误': 1}
MILD_FIRST = ['笔误', '轻微', '实质性']
PENDING_POINTS = 1
STATUSES = {'pass', 'fail', 'untestable'}
KINDS = {'theorem': 'theorem', 'thm': 'theorem', 'lemma': 'lemma', 'lem': 'lemma', 'proposition': 'proposition',
         'prop': 'proposition', 'corollary': 'corollary', 'cor': 'corollary', 'example': 'example', 'ex': 'example',
         'definition': 'definition', 'def': 'definition', 'conjecture': 'conjecture', 'remark': 'remark',
         'table': 'table', 'figure': 'figure', 'algorithm': 'algorithm', 'construction': 'construction',
         'claim': 'claim', 'observation': 'observation', 'equation': 'equation', 'eq': 'equation', 'eqs': 'equation'}


def load(name, default):
    p = DATA / name
    return json.loads(p.read_text(encoding='utf-8')) if p.exists() else default


def save(name, obj):
    (DATA / name).write_text(json.dumps(obj, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')


def say(text):
    (ROOT / 'comment.md').write_text(text, encoding='utf-8')
    print(text)


def now():
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')


def issue():
    return dict(number=int(os.environ.get('ISSUE_NUMBER', '0')), title=os.environ.get('ISSUE_TITLE', ''),
                body=os.environ.get('ISSUE_BODY', ''), user=os.environ.get('ISSUE_USER', ''))


def norm(label):
    return re.sub(r'\s+', ' ', str(label or '')).strip().lower()


def atoms(label):
    """标签里的「Theorem 5.2」「Lemma 4」这类编号，用来匹配两个人写法不同的同一条结论。"""
    out, kind = set(), None
    for tok in re.findall(r'[A-Za-z]+|\d+(?:\.\d+)*', str(label or '')):
        if tok[0].isalpha():
            t = tok.lower()
            kind = KINDS.get(t, KINDS.get(t.rstrip('s'))) or (None if t not in ('and', 'or') else kind)
        elif kind:
            out.add(f'{kind} {tok}')
    return out


def same(a, b):
    return norm(a) == norm(b) or bool(atoms(a) & atoms(b))


def milder(a, b):
    """两个严重程度里较轻的一档；不认识的写法当作笔误。"""
    ra = MILD_FIRST.index(a) if a in MILD_FIRST else 0
    rb = MILD_FIRST.index(b) if b in MILD_FIRST else 0
    return MILD_FIRST[min(ra, rb)]


def fails(s):
    return [c for c in s.get('claims', []) if c.get('status') == 'fail']


def score(s):
    """一篇提交的分值：退回 0 分；有确认问题按最高档；其余（通过、等交叉复核）1 分。"""
    if s['status'] == 'rejected' or not s.get('rerun_ok'):
        return 0
    vals = [c['severity'] for c in s.get('confirmed') or [] if isinstance(c, dict) and c.get('severity') in POINTS]
    return max((POINTS[v] for v in vals), default=PENDING_POINTS)


def flagged(s):
    """AI 检查认为这份全 pass 的提交没有真按原文验算，而且维护者没有推翻。"""
    return (s.get('ai') or {}).get('verdict') == 'flag' and not fails(s) and not isinstance(s.get('override'), list)


def refresh():
    """按规则从 submissions.json 重算每篇提交的状态、确认问题和分数，同步 claims.json 和贡献榜。
    结果只取决于提交本身，所以随时重算都一样。维护者的裁决（override）优先。"""
    subs = load('submissions.json', [])
    claims = load('claims.json', {})
    by_paper = {}
    for s in subs:
        by_paper.setdefault(s['paper'], []).append(s)
    for pid, group in by_paper.items():
        valid = [s for s in group if s.get('rerun_ok') and s.get('override') != 'reject' and not flagged(s)]
        open_labels = []
        for s in group:
            if s.get('override') == 'reject' or not s.get('rerun_ok'):
                s.update(status='rejected', confirmed=[], points=0)
                continue
            if flagged(s):
                s.update(status='flagged', confirmed=[], points=0)
                continue
            if isinstance(s.get('override'), list):
                sev = {c['label']: c.get('severity') for c in fails(s)}
                s['confirmed'] = [dict(label=l, severity=sev.get(l) if sev.get(l) in POINTS else '笔误') for l in s['override']]
                continue
            s.pop('unconfirmed', None)
            confirmed, waiting = [], []
            for c in fails(s):
                peers = [d for o in valid if o['user'] != s['user'] for d in fails(o) if same(c['label'], d['label'])]
                if peers:
                    sev = c.get('severity')
                    for d in peers:
                        sev = milder(sev, d.get('severity'))
                    confirmed.append(dict(label=c['label'], severity=sev))
                else:
                    waiting.append(c['label'])
            s['confirmed'] = confirmed
            s['waiting'] = waiting
            open_labels += [l for l in waiting if not any(same(l, x) for x in open_labels)]
        auditors = {s['user'] for s in valid}
        still_open = bool(open_labels) and len(auditors) < MAX_AUDITORS
        for s in valid:
            if isinstance(s.get('override'), list):
                s['status'] = 'accepted'
            else:
                s['status'] = 'needs_check' if still_open and s.get('waiting') else 'accepted'
                if not still_open:
                    s['unconfirmed'] = s.pop('waiting', [])
            s['points'] = score(s)
        c = claims.get(pid)
        if c and c['status'] == 'claimed':
            continue  # 有人正在做，等他提交或过期
        if not valid:
            claims.pop(pid, None)
        elif still_open:
            claims[pid] = dict(status='check', check=open_labels, auditors=sorted(auditors),
                               user=valid[-1]['user'], at=valid[-1]['at'])
        else:
            claims[pid] = dict(status='done', auditors=sorted(auditors), user=valid[-1]['user'], at=valid[-1]['at'])
    save('submissions.json', subs)
    save('claims.json', claims)
    save('leaderboard.json', board(subs))
    return subs, claims


def board(subs):
    """贡献榜：总分、已定篇数（按确认问题的最高档细分）、等交叉复核篇数。退回的提交不上榜。"""
    agg = {}
    for s in subs:
        if s['status'] not in ('accepted', 'needs_check') or not s.get('points'):
            continue
        b = agg.setdefault(s['user'], dict(user=s['user'], points=0, reviewed=0, pending=0,
                                           sev={k: 0 for k in (*POINTS, '无确认')}))
        b['points'] += s['points']
        if s['status'] == 'accepted':
            b['reviewed'] += 1
            vals = [c['severity'] for c in s.get('confirmed') or [] if c.get('severity') in POINTS]
            b['sev'][max(vals, key=POINTS.get) if vals else '无确认'] += 1
        else:
            b['pending'] += 1
    return sorted(agg.values(), key=lambda b: (-b['points'], b['user']))


def paper_id(text):
    m = re.search(r'\b(\d{4}\.\d{4,5})\b', text)
    return m.group(1) if m else None


def claim():
    it = issue()
    pid = paper_id(it['title'])
    tasks = {t['id'] for t in load('tasks.json', [])}
    claims = load('claims.json', {})
    if not pid or pid not in tasks:
        return say(f'没有找到可领取的论文 `{pid}`。请从审计台的任务列表里选一篇还没审计的论文。')
    c = claims.get(pid)
    if c and c['status'] == 'claimed' and c['user'] != it['user']:
        return say(f'`{pid}` 已经被 @{c["user"]} 领取，请换一篇。')
    if c and c['status'] == 'done':
        return say(f'`{pid}` 已经审完，请换一篇。')
    if c and c['status'] == 'check' and it['user'] in c.get('auditors', []):
        return say(f'`{pid}` 你已经审过了，交叉复核要由别人来做。请换一篇。')
    mine = [k for k, v in claims.items() if v['user'] == it['user'] and v['status'] == 'claimed']
    if len(mine) >= MAX_CLAIMS and pid not in mine:
        return say(f'每人最多同时领取 {MAX_CLAIMS} 篇。你正在审：{", ".join(mine)}。先提交其中一篇再领。')
    check = c.get('check', []) if c and c['status'] == 'check' else (c or {}).get('check_for', [])
    claims[pid] = dict(user=it['user'], status='claimed', at=now(), issue=it['number'])
    if check:
        claims[pid].update(check_for=check, auditors=c.get('auditors', []))
    save('claims.json', claims)
    extra = ''
    if check:
        extra = ('这是一篇**交叉复核**：之前有人认为下面这些结论有错。请自己读原文、按原文定义重写脚本，'
                 '不要照搬别人的脚本，在结果里对每一条给出 pass 或 fail（label 照抄）：\n\n'
                 + '\n'.join(f'- {l}' for l in check) + '\n\n两个人独立判 fail 的结论自动确认，双方都按该档计分。\n\n')
    say(f'已领取 `{pid}`，有效期 {LEASE_HOURS} 小时。\n\n'
        f'论文：https://arxiv.org/abs/{pid}\n\n{extra}'
        f'完成后运行 `python3 tools/desk.py submit {pid} result.json` 提交。')


def extract(body):
    m = re.search(r'```json\s*\n(.*?)\n```', body, re.S)
    if not m:
        raise ValueError('提交里没有 ```json 代码块')
    d = json.loads(m.group(1))
    if not isinstance(d, dict) or not isinstance(d.get('claims'), list):
        raise ValueError('JSON 里缺少 claims 列表')
    for c in d['claims']:
        if c.get('status') not in STATUSES:
            raise ValueError(f'status 只能是 pass/fail/untestable：{c.get("label")}')
        if c.get('status') == 'fail' and not c.get('script'):
            raise ValueError(f'fail 的结论必须附脚本：{c.get("label")}')
    return d


def hollow(src):
    """脚本除了 print 之外没有用到任何变量、函数或运算（比如照抄模板的 print('CHECK pass ...')），就是空跑。
    在 851 个真实脚本上只命中 4 个，都是空跑；只算一次常数的正经脚本也有变量或运算，不受影响。"""
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False  # 语法错误交给复跑去暴露
    return not any((isinstance(n, ast.Name) and n.id != 'print')
                   or isinstance(n, (ast.Attribute, ast.BinOp, ast.Import, ast.ImportFrom)) for n in ast.walk(tree))


def rerun(out):
    """在没有任何 token 的 job 里跑提交者的脚本。只记录 CHECK 行是否与提交一致。"""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    it = issue()
    res = dict(ok=True, error='', paper=paper_id(it['title']), claims=[])
    try:
        d = extract(it['body'])
    except Exception as e:  # noqa: BLE001
        res.update(ok=False, error=str(e))
        (out / 'rerun.json').write_text(json.dumps(res, ensure_ascii=False))
        return
    res['submitted'] = d
    for i, c in enumerate(d['claims']):
        row = dict(label=c.get('label'), status=c.get('status'), severity=c.get('severity', ''), rerun='', agrees=None)
        if c.get('script'):
            f = out / f'claim{i}.py'
            f.write_text(c['script'], encoding='utf-8')
            try:
                p = subprocess.run([sys.executable, '-I', f.name], cwd=out, capture_output=True, text=True, timeout=120)
                lines = [l for l in p.stdout.splitlines() if l.startswith('CHECK ')]
                row['rerun'] = lines[-1][:300] if lines else f'没有 CHECK 行（退出码 {p.returncode}）'
            except subprocess.TimeoutExpired:
                row['rerun'] = '超时（120 秒）'
            row['agrees'] = row['rerun'].split()[1:2] == [c.get('status')]
            if c.get('status') in ('pass', 'fail') and hollow(c['script']):
                row.update(rerun='脚本只打印结果，没有任何计算：' + row['rerun'][:200], agrees=False)
        res['claims'].append(row)
    (out / 'rerun.json').write_text(json.dumps(res, ensure_ascii=False))


def record(out):
    it = issue()
    res = json.loads((Path(out) / 'rerun.json').read_text(encoding='utf-8'))
    if not res['ok']:
        return say(f'提交格式有误：{res["error"]}\n\n请按审计提示词里的 JSON 格式重新提交。')
    pid = res['paper']
    claims = load('claims.json', {})
    c = claims.get(pid)
    if not c or c['user'] != it['user'] or c['status'] != 'claimed':
        return say(f'你现在没有领取 `{pid}`。请先领取再提交。')
    d = res.pop('submitted')
    checked = [x['agrees'] for x in res['claims'] if x['agrees'] is not None]
    rerun_ok = bool(checked) and all(checked)
    rows = '\n'.join(f"| {x['label']} | {x['status']} | {x['severity'] or ''} | {x['rerun'] or '无脚本'} | "
                     f"{'✓' if x['agrees'] else ('✗' if x['agrees'] is False else '—')} |" for x in res['claims'])
    table = f'| 结论 | 提交状态 | 严重程度 | 复跑结果 | 一致 |\n|---|---|---|---|---|\n{rows}\n\n'
    if not rerun_ok:
        why = '没有任何脚本' if not checked else '有脚本的复跑结果和你写的 status 不一致（见 ✗）'
        return say(f'`{pid}` 退回：{why}。领取还在，修好后重新提交即可。\n\n{table}')
    subs = [s for s in load('submissions.json', []) if not (s['paper'] == pid and s['user'] == it['user'])]
    subs.append(dict(paper=pid, user=it['user'], issue=it['number'], at=now(), status='needs_check',
                     summary=str(d.get('summary', ''))[:500], n=len(res['claims']),
                     fails=sum(x['status'] == 'fail' for x in res['claims']), rerun_ok=True,
                     claims=res['claims']))
    c.update(status='submitted', submitted_at=now(), submission=it['number'])
    save('claims.json', claims)
    save('submissions.json', subs)
    subs, claims = refresh()
    s = next(x for x in subs if x['issue'] == it['number'])
    conf = '、'.join(f"{x['label']}（{x['severity']}）" for x in s.get('confirmed', []))
    if s['status'] == 'accepted':
        tail = f'已自动通过，记 {s["points"]} 分。' + (f'与他人独立结果一致、已确认的问题：{conf}。' if conf else '')
        if s.get('unconfirmed'):
            tail += f'没有得到第二个人确认的：{"、".join(s["unconfirmed"])}（不计分）。'
    else:
        tail = (f'暂记 {s["points"]} 分。' + (f'已确认：{conf}。' if conf else '')
                + f'下面这些 fail 等另一个人独立复核：{"、".join(s.get("waiting", []))}。两人都判 fail 就自动确认并按该档计分。')
    say(f'收到 `{pid}` 的审计结果，脚本已在隔离环境复跑，全部一致。\n\n{table}{tail}')


def ai():
    """宿舍机上的监听器（tools/ai_watch.py）以维护者账号评论 "/ai ok|flag|unsure 模型名"，这里记下结论。
    flag 的全 pass 提交不计分、论文重新开放；维护者评论 /accept 可以推翻。只看评论第一行。"""
    it = issue()
    parts = (os.environ.get('COMMENT', '').splitlines() or [''])[0].split()
    if len(parts) < 2 or parts[1] not in ('ok', 'flag', 'unsure'):
        return
    subs = load('submissions.json', [])
    s = next((x for x in subs if x['issue'] == it['number']), None)
    if not s:
        return
    s['ai'] = dict(verdict=parts[1], model=(parts[2] if len(parts) > 2 else '')[:60], at=now())
    save('submissions.json', subs)
    refresh()


def review():
    """维护者裁决，只在有争议时需要：/accept 标签1, 标签2 （指定确认哪些） 或 /reject（作废这份提交）。"""
    it = issue()
    line = os.environ.get('COMMENT', '').splitlines()[0].strip() if os.environ.get('COMMENT') else ''
    subs = load('submissions.json', [])
    s = next((x for x in subs if x['issue'] == it['number']), None)
    if not s:
        return say('没有找到这个 issue 对应的提交。')
    if line.startswith('/reject'):
        s['override'] = 'reject'
    else:
        s['override'] = [l.strip() for l in line[len('/accept'):].split(',') if l.strip()]
    s['reviewed_at'] = now()
    save('submissions.json', subs)
    subs, _ = refresh()
    s = next(x for x in subs if x['issue'] == it['number'])
    say(f'维护者已裁决 `{s["paper"]}`：' + ('作废，不计分。' if s['status'] == 'rejected' else
        f'记 {s["points"]} 分。' + (f'确认的问题：{"、".join(c["label"] for c in s["confirmed"])}。' if s['confirmed'] else '')))


def expire():
    claims = load('claims.json', {})
    t = time.time()
    gone = [k for k, v in claims.items() if v['status'] == 'claimed'
            and t - datetime.strptime(v['at'], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc).timestamp() > LEASE_HOURS * 3600]
    for k in gone:
        del claims[k]
    save('claims.json', claims)
    refresh()  # 过期的交叉复核领取会重新开放
    print('released', gone)


if __name__ == '__main__':
    cmd = sys.argv[1]
    {'claim': claim, 'review': review, 'ai': ai, 'expire': expire, 'refresh': refresh}.get(cmd, lambda: None)()
    if cmd == 'rerun':
        rerun(sys.argv[2])
    elif cmd == 'record':
        record(sys.argv[2])
