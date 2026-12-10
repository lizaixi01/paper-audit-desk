#!/usr/bin/env python3
"""把 AI4math 侦察出的候选论文合并进站点待领池（维护者本机运行，一次性）。

输入：/Users/zaixi/AI4math/paper/scout/candidates.jsonl
写入：data/tasks.json（去重、排除已审）、data/overview.json、data/directions.json。
额外字段 citations/why/source 供排序与说明，site.js 会忽略未知字段。
"""
import json
import re
from pathlib import Path

OUT = Path(__file__).resolve().parents[1]
DATA = OUT / 'data'
SCOUT = Path('/Users/zaixi/AI4math/paper/scout/candidates.jsonl')

DIRECTIONS = [
    dict(id='seq', pat=r'sequence|boolean|bent|nonlinear|differential|apn|cipher|crypt|correlation|walsh|s-box|zcz|complementary|ambiguity|spectrum'),
    dict(id='code', pat=r'\bcodes?\b|coding|mds|reed|cyclic|self-dual|lcd|hull|decod|weight distribution|locally repairable|lrc'),
    dict(id='graph', pat=r'graph|design|combinator|matroid|hypergraph|ramsey|zarankiewicz|latin|tree|coloring|colouring|permutation|partition|extremal|set system|intersecting'),
    dict(id='nt', pat=r'prime|polynomial|finite field|number|modular|group|ring|algebra|elliptic|character|gauss|quadratic|equation|matri|integer|inequalit|identity|sum'),
    dict(id='alg', pat=r'algorithm|complexity|np-|approximation|scheduling|optimi|learning|network|game|quantum|protocol|automat|language|computab'),
    dict(id='other', pat=r'.'),
]


def topic(title):
    t = (title or '').lower()
    return next(d['id'] for d in DIRECTIONS if re.search(d['pat'], t))


def main():
    tasks = json.load(open(DATA / 'tasks.json', encoding='utf-8'))
    papers = json.load(open(DATA / 'papers.json', encoding='utf-8'))
    known = {t['id'] for t in tasks} | {p['id'] for p in papers}
    before = len(tasks)

    cands = [json.loads(l) for l in SCOUT.read_text(encoding='utf-8').splitlines() if l.strip()]
    added = []
    for c in cands:
        pid = re.sub(r'v\d+$', '', c['arxiv'])
        if pid in known:
            continue
        known.add(pid)
        title = c.get('title') or ''
        year = c.get('year') or ((2000 + int(pid[:2])) if pid[:2].isdigit() else None)
        added.append(dict(id=pid, title=title,
                          year=int(year) if str(year).isdigit() else None,
                          field=None, topic=topic(title),
                          citations=c.get('citations') or 0,
                          citations_checked=False,
                          cls=c.get('class'), why=(c.get('why') or '')[:200],
                          source='workbuddy-scout', added_by='workbuddy-hy4'))
    tasks.extend(added)

    # 侦察来源按引用数降序排在最前，其余保持原顺序
    scout_ids = {t['id'] for t in added}
    scout = sorted([t for t in tasks if t['id'] in scout_ids],
                   key=lambda t: (-t.get('citations', 0), t['id']))
    rest = [t for t in tasks if t['id'] not in scout_ids]
    tasks = scout + rest
    json.dump(tasks, open(DATA / 'tasks.json', 'w', encoding='utf-8'),
              ensure_ascii=False, indent=1)

    ov = json.load(open(DATA / 'overview.json', encoding='utf-8'))
    ov['open_tasks'] = len(tasks)
    json.dump(ov, open(DATA / 'overview.json', 'w', encoding='utf-8'),
              ensure_ascii=False, indent=1)

    dirs = json.load(open(DATA / 'directions.json', encoding='utf-8'))
    for d in dirs:
        d['open'] = sum(t.get('topic') == d['id'] for t in tasks)
    json.dump(dirs, open(DATA / 'directions.json', 'w', encoding='utf-8'),
              ensure_ascii=False, indent=1)

    print(json.dumps(dict(before=before, added=len(added), after=len(tasks),
                          by_class={k: sum(t.get('cls') == k for t in added) for k in ('A', 'B')},
                          open_tasks=len(tasks)), ensure_ascii=False))


if __name__ == '__main__':
    main()
