"""从 AI4math 的 Lean 审计结果生成 Lean 分明细（data/lean_credits.json 里 source=AI4math 的行）。
  python3 tools/lean_credit.py [GitHub 用户名]      默认 lizaixi01（AI4math 的运行者）

规则见 tools/ci.py 的 LEAN_POINTS：
- formalise：每篇已审论文 5 分。AI4math 的每条命题都由两个 agent 独立形式化、Lean 内核判定两版等价，等同于审核冻结。
- prove：每条被 Lean 证明成立的结论 1 分。
- refute：Lean 确认有实质性问题的论文（findings.json，经两版证伪并排除形式化错误）每篇 30 分 × 知名度赏金；
  只算一次，取最高档。被证伪但查明是我们自己形式化写错的（ours）不得分；属于笔误的按 refute_misprint。
- 被证伪、还没排除形式化错误的（disproved 但不在 findings 里）暂不计分，核实后再加。
重跑会替换全部 source=AI4math 的行，其他来源的行不动。"""
import json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402

DATA = ci.DATA


def credits(papers, findings, user):
    confirmed = {f['paper'] for f in findings}
    rows = []
    for p in papers:
        pid, mult = p['id'], ci.bounty(p.get('citations'))
        base = dict(user=user, paper=pid, source='AI4math')
        if p.get('statements'):
            rows.append(dict(base, kind='formalise', count=1, points=ci.LEAN_POINTS['formalise']))
        if p.get('proved'):
            rows.append(dict(base, kind='prove', count=p['proved'], points=p['proved'] * ci.LEAN_POINTS['prove']))
        if pid in confirmed:
            rows.append(dict(base, kind='refute', count=1, mult=mult, points=ci.LEAN_POINTS['refute'] * mult))
        elif p.get('misprint'):
            rows.append(dict(base, kind='refute_misprint', count=1, mult=mult, points=ci.LEAN_POINTS['refute_misprint'] * mult))
    return rows


def main():
    user = sys.argv[1] if len(sys.argv) > 1 else 'lizaixi01'
    keep = [c for c in ci.load('lean_credits.json', []) if c.get('source') != 'AI4math']
    rows = credits(ci.load('papers.json', []), ci.load('findings.json', []), user)
    ci.save('lean_credits.json', keep + rows)
    total = sum(r['points'] for r in rows)
    by = {}
    for r in rows:
        by[r['kind']] = by.get(r['kind'], 0) + r['points']
    print(json.dumps(dict(user=user, rows=len(rows), points=total, by_kind=by), ensure_ascii=False))


if __name__ == '__main__':
    main()
