"""把 AI4math 的 Lean 定理库（Mathlib2）导出成网站数据 data/library.json（维护者本机运行）。
usage: python3 tools/export_library.py <AI4math 仓库路径>
只读 forge/data/ledger.jsonl；每条都已由 Lean 内核检查，可以在 AI4math 仓库里整库重放。"""
import json, re, sys
from pathlib import Path

SRC = Path(sys.argv[1]).resolve()
OUT = Path(__file__).resolve().parents[1] / 'data' / 'library.json'
ORIGIN = {'paper': '论文', 'conjecture': '猜想', 'external': '外部题库', 'decomposition': '拆解引理', 'definition': '定义'}


def main():
    rows = []
    for line in (SRC / 'forge/data/ledger.jsonl').read_text(encoding='utf-8').splitlines():
        if not line.strip():
            continue
        d = json.loads(line)
        m = re.search(r'arxiv\.org/abs/(\d{4}\.\d{4,5})', d.get('source') or '')
        rows.append(dict(name=d['name'], kind=d.get('kind'), origin=ORIGIN.get(d.get('origin'), d.get('origin') or ''),
                         paper=m.group(1) if m else '', statement=(d.get('statement') or '')[:800],
                         informal=(d.get('informal') or '')[:300], shard=d.get('shard') or '',
                         at=(d.get('admitted_at') or '')[:10]))
    rows.sort(key=lambda r: r['at'], reverse=True)
    OUT.write_text(json.dumps(rows, ensure_ascii=False, separators=(',', ':')) + '\n', encoding='utf-8')
    kinds = {k: sum(r['kind'] == k for r in rows) for k in ('proved', 'disproved', 'definition')}
    print(json.dumps(dict(total=len(rows), **kinds), ensure_ascii=False))


if __name__ == '__main__':
    main()
