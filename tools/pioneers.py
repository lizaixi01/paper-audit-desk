"""审计先驱者：给 Python 审计流程停收（2026-12-10）之前交过 Python 审计的人的补偿（只推荐过论文的不算）。名单只生成一次，写进 data/badges.json，以后不再变。

编号：维护者（AI4math 的 111 篇早于审计台）是 No.001，其余按首次提交审计的 issue 号。
  python3 tools/pioneers.py
"""
import json
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'
FOUNDER = 'lizaixi01'
CUTOFF = '2026-12-10'


def roll():
    subs = json.loads((DATA / 'submissions.json').read_text(encoding='utf-8'))
    board = json.loads((DATA / 'leaderboard.json').read_text(encoding='utf-8'))
    first = {}
    for s in subs:
        if s.get('status') != 'rejected':
            first[s['user']] = min(first.get(s['user'], s['issue']), s['issue'])
    people = [b['user'] for b in board if b['user'] in first or b['user'] == FOUNDER]
    order = sorted(people, key=lambda u: (u != FOUNDER, first.get(u, 0), u.lower()))
    pts = {b['user']: b for b in board}
    return [dict(user=u, badge='pioneer', no=i + 1, since=CUTOFF,
                 note='维护者 · AI4math 先行审计 111 篇' if u == FOUNDER else
                 f'首次提交 issue #{first[u]}',
                 clue_points=pts[u].get('clue_points', pts[u].get('points', 0)))
            for i, u in enumerate(order)]


if __name__ == '__main__':
    p = DATA / 'badges.json'
    if p.exists():
        raise SystemExit('data/badges.json 已存在：先驱者名单只生成一次')
    rows = roll()
    p.write_text(json.dumps(rows, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    for r in rows:
        print(f"No.{r['no']:03d} @{r['user']}  {r['note']}")
