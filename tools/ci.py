"""GitHub Actions 用的审计台后端（没有服务器，状态都在 data/*.json 里）。
  python3 tools/ci.py claim            领取：读 ISSUE_* 环境变量，写 data/claims.json
  python3 tools/ci.py rerun <dir>      复跑：从提交里取出脚本，在无权限的 job 里逐个运行，结果写 <dir>/rerun.json
  python3 tools/ci.py record <dir>     记录：把提交和复跑结果写进 data/submissions.json
  python3 tools/ci.py accept           采纳：维护者打 accepted 标签后计分
  python3 tools/ci.py expire           过期：超过 LEASE_HOURS 没提交的领取自动释放
所有命令把要回复给用户的话写到 comment.md。"""
import json, os, re, subprocess, sys, time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
LEASE_HOURS = 24
MAX_CLAIMS = 3
POINTS = {'实质性': 10, '轻微': 3, '笔误': 1}
PENDING_POINTS = 1
STATUSES = {'pass', 'fail', 'untestable'}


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


def severity(s):
    """复核通过的提交里，确认问题中的最高严重程度；没有确认问题返回 None。"""
    confirmed = s.get('confirmed') or []
    vals = [c.get('severity') for c in s.get('claims', []) if c.get('label') in confirmed and c.get('severity') in POINTS]
    return max(vals, key=POINTS.get) if vals else None


def score(s):
    """一篇提交的分值：复核通过取确认问题的最高档（无确认问题 1 分）；复跑通过待人工复核 1 分；复跑没通过 0 分。"""
    if s['status'] != 'accepted':
        return PENDING_POINTS if s.get('rerun_ok') else 0
    return POINTS.get(severity(s), PENDING_POINTS)


def board():
    """按提交里的人汇总贡献榜：总分、已人工审核篇数（按确认问题的最高严重程度细分）、复跑通过待人工审核篇数。
    复跑没通过的提交不计分、不上榜。"""
    agg = {}
    for s in load('submissions.json', []):
        if s['status'] not in ('accepted', 'needs_review'):
            continue
        pts = score(s)
        if not pts:
            continue
        b = agg.setdefault(s['user'], dict(user=s['user'], points=0, reviewed=0, pending=0,
                                           sev={k: 0 for k in (*POINTS, '无确认')}))
        b['points'] += pts
        if s['status'] == 'accepted':
            b['reviewed'] += 1
            b['sev'][severity(s) or '无确认'] += 1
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
    if c and c['status'] in ('claimed', 'submitted') and c['user'] != it['user']:
        return say(f'`{pid}` 已经被 @{c["user"]} 领取（{c["status"]}），请换一篇。')
    mine = [k for k, v in claims.items() if v['user'] == it['user'] and v['status'] == 'claimed']
    if len(mine) >= MAX_CLAIMS and pid not in mine:
        return say(f'每人最多同时领取 {MAX_CLAIMS} 篇。你正在审：{", ".join(mine)}。先提交其中一篇再领。')
    claims[pid] = dict(user=it['user'], status='claimed', at=now(), issue=it['number'])
    save('claims.json', claims)
    say(f'已领取 `{pid}`，有效期 {LEASE_HOURS} 小时。\n\n'
        f'论文：https://arxiv.org/abs/{pid}\n\n'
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
    if not c or c['user'] != it['user']:
        return say(f'你还没有领取 `{pid}`。请先领取再提交。')
    subs = load('submissions.json', [])
    if any(s['paper'] == pid and s['user'] == it['user'] and s['status'] == 'accepted' for s in subs):
        return say(f'`{pid}` 已复核通过，无需重复提交。')
    c.update(status='submitted', submitted_at=now(), submission=it['number'])
    save('claims.json', claims)
    d = res.pop('submitted')
    subs = [s for s in subs if not (s['paper'] == pid and s['user'] == it['user'])]
    fails = [x for x in res['claims'] if x['status'] == 'fail']
    checked = [x['agrees'] for x in res['claims'] if x['agrees'] is not None]
    subs.append(dict(paper=pid, user=it['user'], issue=it['number'], at=now(), status='needs_review',
                     summary=str(d.get('summary', ''))[:500], n=len(res['claims']),
                     fails=len(fails), rerun_ok=bool(checked) and all(checked),
                     claims=res['claims']))
    save('submissions.json', subs)
    save('leaderboard.json', board())
    rows = '\n'.join(f"| {x['label']} | {x['status']} | {x['severity'] or ''} | {x['rerun'] or '无脚本'} | "
                     f"{'✓' if x['agrees'] else ('✗' if x['agrees'] is False else '—')} |" for x in res['claims'])
    say(f'收到 `{pid}` 的审计结果，共 {len(res["claims"])} 条，其中 fail {len(fails)} 条。脚本已在隔离环境复跑：\n\n'
        f'| 结论 | 提交状态 | 严重程度 | 复跑结果 | 一致 |\n|---|---|---|---|---|\n{rows}\n\n'
        '下一步由维护者人工复核：fail 的结论会对照原文排除误报，确认后再用 Lean 形式化。复核通过后计分。')


def accept():
    it = issue()
    pid = paper_id(it['title'])
    subs = load('submissions.json', [])
    s = next((x for x in subs if x['issue'] == it['number']), None)
    if not s:
        return say('没有找到这个 issue 对应的提交。')
    confirmed = [l.strip() for l in os.environ.get('CONFIRMED', '').split(',') if l.strip()]
    s.update(status='accepted', accepted_at=now(), confirmed=confirmed)
    pts = score(s)
    s['points'] = pts
    save('submissions.json', subs)
    claims = load('claims.json', {})
    if pid in claims:
        claims[pid]['status'] = 'done'
        save('claims.json', claims)
    save('leaderboard.json', board())
    say(f'维护者已复核 `{pid}`，记 {pts} 分。' + (f'确认的问题：{", ".join(confirmed)}。' if confirmed else ''))


def expire():
    claims = load('claims.json', {})
    t = time.time()
    gone = [k for k, v in claims.items() if v['status'] == 'claimed'
            and t - datetime.strptime(v['at'], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc).timestamp() > LEASE_HOURS * 3600]
    for k in gone:
        del claims[k]
    if gone:
        save('claims.json', claims)
    print('released', gone)


if __name__ == '__main__':
    cmd = sys.argv[1]
    {'claim': claim, 'accept': accept, 'expire': expire}.get(cmd, lambda: None)()
    if cmd == 'rerun':
        rerun(sys.argv[2])
    elif cmd == 'record':
        record(sys.argv[2])
