#!/usr/bin/env python3
"""重算每个人每天领了多少、交了多少，写 data/activity.json（用户页热力图用）。

只算完成的 Lean 工作，Python 时期的审计不算：
- 提交：审核冻结了的 Lean 形式化（至少一条命题冻结，和计分规则一样，日期取冻结那天）、
  审核（reviews）、证明或证伪（result）、等价证明（equiv），一个 issue 算一次；AI4math 先行做的 Lean 审计（lean_credits.json 里 source=AI4math）按同样口径算：
  每篇形式化一次、每条证明一次、每篇确认问题一次。
- 领取：形式化被冻结了的论文，每人每篇算一次。日期取这个人领这篇的 claim issue，没有 issue 的取形式化那天。
日期按北京时间（UTC+8）。每次都从全部数据整体重算，重跑不会重复计数。

AI4math 的日期：证明、证伪用 records.json 里每条结论的完成时间；形式化取这篇最早一条结论的时间，
一条都没有记录的取它们录进审计台的那天（AI4MATH_DAY）。

用法：python3 tools/activity.py        # 需要 GH_TOKEN 或 GITHUB_TOKEN（查 claim 和 equiv issue 的日期）
输出：{"updated": "...", "users": {"<用户>": {"YYYY-MM-DD": [领取, 提交], ...}, ...}}
"""
import json
import os
import re
import sys
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / 'data'
REPO = os.environ.get('GITHUB_REPOSITORY', 'lizaixi01/paper-audit-desk')
CN = timezone(timedelta(hours=8))
AI4MATH_DAY = '2026-12-08'
CLAIM = re.compile(r'^claim\s+(\S+)', re.I)


def day(stamp):
    """ISO（带 Z）或 records.json 的 'YYYY-MM-DD HH:MM'（UTC）→ 北京时间日期。"""
    s = str(stamp or '').strip().replace(' ', 'T').rstrip('Z')
    if not s:
        return ''
    t = datetime.fromisoformat(s[:19] if len(s) > 16 else s)
    if t.tzinfo is None:
        t = t.replace(tzinfo=timezone.utc)
    return t.astimezone(CN).strftime('%Y-%m-%d')


def norm(pid):
    return re.sub(r'v\d+$', '', str(pid or '').strip())


def aggregate(issues, lean, credits, records):
    users = {}

    def add(user, when, k):
        if not user or not when:
            return
        row = users.setdefault(user, {}).setdefault(when, [0, 0])
        row[k] += 1

    created = {it['number']: day(it['created_at']) for it in issues if it.get('number')}
    claimed = {}  # (用户小写, 论文) → 最早 claim 日期
    for it in sorted(issues, key=lambda x: x['created_at']):
        m = CLAIM.match((it.get('title') or '').strip())
        user = (it.get('user') or {}).get('login') or ''
        if m and user and not it.get('pull_request'):
            claimed.setdefault((user.lower(), norm(m.group(1))), day(it['created_at']))

    # 参与者在审计台交的 Lean：一个 issue 算一次（一次审核覆盖一整份形式化的每一条）
    seen = set()

    def sub(x, when):
        key = (x.get('user'), x.get('issue') or id(x))
        if x.get('user') and key not in seen:
            seen.add(key)
            add(x['user'], when, 1)

    # 形式化和计分规则一致：至少一条命题被冻结（之后证明、证伪也算）才算完成，日期取最早冻结那天
    frozen = {}
    for c in (lean.get('claims') or {}).values():
        if c.get('status') in ('frozen', 'proved', 'refuted'):
            oks = [r['at'] for r in c.get('reviews') or [] if r.get('verdict') == 'ok' and r.get('at')]
            frozen.setdefault(c.get('form'), []).extend(oks)
    took = set()
    for f in (lean.get('forms') or {}).values():
        if f.get('id') not in frozen:
            continue
        u, when = f.get('user'), day(min(frozen[f['id']], default=f.get('at')))
        sub(f, when)
        key = ((u or '').lower(), norm(f.get('paper')))
        if u and key not in took:
            took.add(key)
            add(u, claimed.get(key) or when, 0)
    for c in (lean.get('claims') or {}).values():
        for r in c.get('reviews') or []:
            sub(r, day(r.get('at')))
        res = c.get('result') or {}
        if res.get('user'):
            sub(res, day(res.get('at')))
        for e in c.get('equiv') or []:
            sub(e, day(e.get('at')) if e.get('at') else created.get(e.get('issue'), ''))

    # AI4math 先行的 Lean 审计
    recs = {}
    for r in records:
        recs.setdefault(r.get('paper'), []).append(r)
    for c in credits:
        if c.get('source') != 'AI4math':
            continue
        u, pid, rs = c.get('user'), c.get('paper'), recs.get(c.get('paper'), [])
        first = min((day(r['at']) for r in rs if r.get('at')), default=AI4MATH_DAY)
        if c.get('kind') == 'formalise':
            add(u, first, 1)
            key = ((u or '').lower(), norm(pid))
            if key not in took:
                took.add(key)
                add(u, claimed.get(key) or first, 0)
        elif c.get('kind') == 'prove':
            days = sorted(day(r['at']) for r in rs if r.get('kind') == 'proved' and r.get('at'))
            n = int(c.get('count') or 0)
            days = (days + [first] * n)[:n]
            for d in days:
                add(u, d, 1)
        elif c.get('kind') in ('refute', 'refute_misprint'):
            add(u, max((day(r['at']) for r in rs if r.get('kind') == 'disproved' and r.get('at')), default=first), 1)

    return {u: dict(sorted(d.items())) for u, d in sorted(users.items(), key=lambda x: x[0].lower())}


def fetch_issues():
    token = os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN')
    headers = {'Accept': 'application/vnd.github+json', 'User-Agent': 'paper-audit-desk-activity'}
    if token:
        headers['Authorization'] = 'Bearer ' + token
    out, page = [], 1
    while True:
        url = f'https://api.github.com/repos/{REPO}/issues?state=all&per_page=100&page={page}&sort=created&direction=asc'
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=30) as r:
            rows = json.load(r)
        out += [{'number': x.get('number'), 'title': x.get('title'), 'user': {'login': (x.get('user') or {}).get('login')},
                 'created_at': x.get('created_at'), 'pull_request': bool(x.get('pull_request'))} for x in rows]
        if len(rows) < 100:
            return out
        page += 1


def load(name, default):
    p = DATA / name
    return json.loads(p.read_text(encoding='utf-8')) if p.exists() else default


def main():
    try:
        issues = fetch_issues()
    except Exception as e:  # 取不到就保留旧文件，不写半份数据
        print('取 issue 失败，activity.json 不动：', e, file=sys.stderr)
        return 0
    users = aggregate(issues, load('lean.json', {}), load('lean_credits.json', []), load('records.json', []))
    path = DATA / 'activity.json'
    old = load('activity.json', {})
    if old.get('users') == users:
        return 0
    stamp = datetime.now(CN).strftime('%Y-%m-%d %H:%M')
    path.write_text(json.dumps({'updated': stamp, 'users': users}, ensure_ascii=False, separators=(',', ':')) + '\n', encoding='utf-8')
    print('activity.json：', len(users), '人')
    return 0


if __name__ == '__main__':
    sys.exit(main())
