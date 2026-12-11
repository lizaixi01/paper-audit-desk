#!/usr/bin/env python3
"""重算每个人每天得了多少 Lean 分，写 data/activity.json（用户页热力图用）。

直接用贡献榜的计分明细 data/lean_credits.json，只给每一行找到「哪天得的」，所以全年加起来就等于贡献榜上的 Lean 分，
规则（审核作废不得分、赏金倍数、笔误十分之一……）完全一致。Python 时期的线索分不算。

每一行的日期（北京时间）：
- formalise（ref=A<n>）：这份形式化最早一条命题被审核冻结的那天
- review / equiv（ref=#<issue>）：那次审核 / 等价证明的日期
- prove、refute、refute_misprint（ref=命题）：证明或证伪通过那天
- second、second_misprint（ref=命题）：第二版和它证明等价那天（问题被确认的那天）
- correct（ref=命题）：misformal 报告的日期
- AI4math 先行的审计（source=AI4math）：证明、证伪用 records.json 里每条结论的完成时间，
  形式化取这篇最早一条结论的时间；一条记录都没有的取它们录进审计台的那天（AI4MATH_DAY）
找不到日期的行记在 FALLBACK_DAY，不丢分。

用法：python3 tools/activity.py        # 需要 GH_TOKEN 或 GITHUB_TOKEN（查等价证明 issue 的日期）
输出：{"updated": "...", "users": {"<用户>": {"YYYY-MM-DD": 分, ...}, ...}}
"""
import json
import os
import sys
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / 'data'
REPO = os.environ.get('GITHUB_REPOSITORY', 'lizaixi01/paper-audit-desk')
CN = timezone(timedelta(hours=8))
AI4MATH_DAY = '2026-12-08'
FALLBACK_DAY = '2026-12-10'   # Lean 流程上线那天


def day(stamp):
    """ISO（带 Z）或 records.json 的 'YYYY-MM-DD HH:MM'（UTC）→ 北京时间日期。"""
    s = str(stamp or '').strip().replace(' ', 'T').rstrip('Z')
    if not s:
        return ''
    t = datetime.fromisoformat(s[:19] if len(s) > 16 else s)
    if t.tzinfo is None:
        t = t.replace(tzinfo=timezone.utc)
    return t.astimezone(CN).strftime('%Y-%m-%d')


def issue_no(ref):
    return int(ref[1:]) if ref.startswith('#') and ref[1:].isdigit() else None


def aggregate(issues, lean, credits, records):
    created = {it['number']: it['created_at'] for it in issues if it.get('number')}
    claims = lean.get('claims') or {}

    frozen, review_at, equiv_at = {}, {}, {}
    for c in claims.values():
        for r in c.get('reviews') or []:
            if r.get('at'):
                review_at.setdefault(r.get('issue'), r['at'])
                if r.get('verdict') == 'ok':
                    frozen.setdefault(c.get('form'), []).append(r['at'])
        for e in c.get('equiv') or []:
            equiv_at[e.get('issue')] = e.get('at') or created.get(e.get('issue'), '')

    def when_second(c):
        """问题被确认的那天：出自另一个人的第二版和它证明等价，取最早那次。"""
        ts = [equiv_at.get(e.get('issue'), '') for e in c.get('equiv') or []
              if (claims.get(e.get('other')) or {}).get('user', '').lower() != c.get('user', '').lower()]
        ts = [t for t in ts if t]
        return min(ts) if ts else (c.get('result') or {}).get('at', '')

    recs = {}
    for r in records:
        recs.setdefault(r.get('paper'), []).append(r)

    users = {}

    def add(user, d, pts):
        if user and pts:
            row = users.setdefault(user, {})
            d = d or FALLBACK_DAY
            row[d] = row.get(d, 0) + pts

    for cr in credits:
        u, kind, ref, pts = cr.get('user'), cr.get('kind'), str(cr.get('ref') or ''), cr.get('points') or 0
        if cr.get('source') == 'AI4math':
            rs = recs.get(cr.get('paper'), [])
            first = min((day(r['at']) for r in rs if r.get('at')), default=AI4MATH_DAY)
            if kind == 'prove':   # 按条分到每条证明的完成日
                n = int(cr.get('count') or 1)
                days = sorted(day(r['at']) for r in rs if r.get('kind') == 'proved' and r.get('at'))
                for d in (days + [first] * n)[:n]:
                    add(u, d, pts / n)
            elif kind in ('refute', 'refute_misprint'):
                add(u, max((day(r['at']) for r in rs if r.get('kind') == 'disproved' and r.get('at')), default=first), pts)
            else:
                add(u, first, pts)
            continue
        c = claims.get(ref) or {}
        if kind == 'formalise':
            t = min(frozen.get(ref) or [''])
        elif kind == 'review':
            t = review_at.get(issue_no(ref), '')
        elif kind == 'equiv':
            t = equiv_at.get(issue_no(ref), '')
        elif kind in ('prove', 'refute', 'refute_misprint'):
            t = (c.get('result') or {}).get('at', '')
        elif kind in ('second', 'second_misprint'):
            t = when_second(c)
        elif kind == 'correct':
            t = min((r['at'] for r in c.get('reports') or [] if r.get('user') == u and r.get('at')), default='')
        else:
            t = ''
        add(u, day(t), pts)

    return {u: {d: (round(v, 2) if v % 1 else int(v)) for d, v in sorted(row.items())}
            for u, row in sorted(users.items(), key=lambda x: x[0].lower())}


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
        out += [{'number': x.get('number'), 'created_at': x.get('created_at')} for x in rows if not x.get('pull_request')]
        if len(rows) < 100:
            return out
        page += 1


def load(name, default):
    p = DATA / name
    return json.loads(p.read_text(encoding='utf-8')) if p.exists() else default


def main():
    try:
        issues = fetch_issues()
    except Exception as e:  # 取不到 issue 也能算：只有等价证明的日期要用，缺了记在 FALLBACK_DAY
        print('取 issue 失败，等价证明的日期按', FALLBACK_DAY, '算：', e, file=sys.stderr)
        issues = []
    users = aggregate(issues, load('lean.json', {}), load('lean_credits.json', []), load('records.json', []))
    if load('activity.json', {}).get('users') == users:
        return 0
    stamp = datetime.now(CN).strftime('%Y-%m-%d %H:%M')
    (DATA / 'activity.json').write_text(json.dumps({'updated': stamp, 'users': users}, ensure_ascii=False,
                                                   separators=(',', ':')) + '\n', encoding='utf-8')
    print('activity.json：', len(users), '人')
    return 0


if __name__ == '__main__':
    sys.exit(main())
