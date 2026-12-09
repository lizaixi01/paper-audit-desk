"""给论文补引用数（知名度榜和赏金用）。数据来自 Semantic Scholar 公开接口，只发送 arXiv 编号。
  python3 tools/citations.py            补 data/tasks.json 里还没有引用数的论文（已有的不动）
  python3 tools/citations.py --all      全部重新取
只用标准库。取不到的保持原样，不报错。"""
import json, sys, time, urllib.request
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'
API = 'https://api.semanticscholar.org/graph/v1/paper/batch?fields=citationCount'
UA = {'User-Agent': 'paper-audit-desk-citations/1.0', 'Content-Type': 'application/json'}


def fetch(ids, tries=5):
    """{arXiv 编号: 引用数}；单批最多 500 篇。"""
    out = {}
    for i in range(0, len(ids), 400):
        chunk = ids[i:i + 400]
        body = json.dumps({'ids': [f'ARXIV:{x}' for x in chunk]}).encode()
        for k in range(tries):
            try:
                req = urllib.request.Request(API, data=body, headers=UA)
                with urllib.request.urlopen(req, timeout=60) as r:
                    rows = json.loads(r.read().decode())
                break
            except Exception as e:  # noqa: BLE001  限流时退避重试
                if k == tries - 1:
                    print(f'放弃这一批：{e}', file=sys.stderr)
                    rows = [None] * len(chunk)
                    break
                time.sleep(5 * (k + 1))
        for x, row in zip(chunk, rows):
            if row and row.get('citationCount') is not None:
                out[x] = row['citationCount']
        time.sleep(2)
    return out


def main():
    path = DATA / 'tasks.json'
    tasks = json.loads(path.read_text(encoding='utf-8'))
    todo = [t['id'] for t in tasks if '--all' in sys.argv or (not t.get('citations') and not t.get('citations_checked'))]
    got = fetch(todo)
    for t in tasks:
        if t['id'] in todo:
            t['citations_checked'] = True
            if t['id'] in got:
                t['citations'] = got[t['id']]
    if todo:
        path.write_text(json.dumps(tasks, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    print(json.dumps(dict(asked=len(todo), got=len(got)), ensure_ascii=False))


if __name__ == '__main__':
    main()
