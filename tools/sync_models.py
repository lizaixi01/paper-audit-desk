#!/usr/bin/env python3
"""维护模型榜认的模型名单 tools/models.json（移植自 goldbach-proofs 的 tools/sync_models.py，Apache-2.0）。

  python3 tools/sync_models.py            # 从 OpenRouter 拉最新模型，列出名单里还没有的（不写文件；--all 也拉 models.dev）
  python3 tools/sync_models.py --write    # 把新模型补进名单
  python3 tools/sync_models.py --audit    # 列出 data/lean.json 里自报了、但不在名单里的模型（可能是新模型，也可能是乱填）

只收开发方认得出的模型（agents.PROVIDERS）；名字统一用 agents.model() 的写法（去掉网关前缀、推理强度后缀）。
"""
import gzip
import re
import json
import sys
import urllib.request
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
import agents  # noqa: E402
import lean_store  # noqa: E402

CATALOG = ROOT / 'tools' / 'models.json'
# 只用 OpenRouter：它收的是能调用的正式模型；models.dev 还收各家微调、量化版，太杂（--all 时也拉它）
SOURCES = ('https://openrouter.ai/api/v1/models',)
ALL_SOURCES = SOURCES + ('https://models.dev/api.json',)
SKIP = re.compile(r'(image|video|vision|tts|stt|voice|embed|audio|omni|-vl\b|guard|moderation|search|realtime|transcribe)')


def fetch_json(url):
    req = urllib.request.Request(url, headers={'Accept': 'application/json', 'Accept-Encoding': 'gzip',
                                               'User-Agent': 'paper-audit-desk-model-sync/1.0'})
    with urllib.request.urlopen(req, timeout=30) as r:
        raw = r.read()
        if r.headers.get('Content-Encoding', '').lower() == 'gzip':
            raw = gzip.decompress(raw)
        return json.loads(raw)


def raw_ids(payload):
    """OpenRouter：{"data": [{"id": "anthropic/claude-…"}]}；models.dev：{"<provider>": {"models": {"<id>": …}}}。"""
    if isinstance(payload, dict) and isinstance(payload.get('data'), list):
        return [x.get('id', '') for x in payload['data'] if isinstance(x, dict)]
    out = []
    for block in (payload or {}).values() if isinstance(payload, dict) else []:
        if isinstance(block, dict) and isinstance(block.get('models'), dict):
            out += list(block['models'])
    return out


def upstream(sources=SOURCES):
    """上游的 {模型 id: 开发方}；只留认得出开发方的文本模型。"""
    found = {}
    for url in sources:
        try:
            ids = raw_ids(fetch_json(url))
        except Exception as e:  # noqa: BLE001  一个源拉不到就用另一个
            print(f'拉取失败 {url}: {e}', file=sys.stderr)
            continue
        for x in ids:
            m, _ = agents.model(x)
            p = agents.provider(m) if m != agents.UNKNOWN else None
            if p and ' ' not in m and '/' not in m and len(m) <= 60 and not SKIP.search(m):
                found.setdefault(m, p)
    return found


def audit():
    """lean.json 里自报过、不在名单里的模型，按提交次数排。"""
    lean = lean_store.load(ROOT / 'data' / 'lean.json')
    seen = Counter()
    for rec in list(lean.get('forms', {}).values()) + [c.get('result') or {} for c in lean.get('claims', {}).values()]:
        raw = (rec.get('agent') or {}).get('model_claimed') or (rec.get('agent') or {}).get('model')
        if raw and raw != agents.UNKNOWN and not agents.known(raw):
            seen[raw] += 1
    return seen.most_common()


def main(argv):
    doc = json.loads(CATALOG.read_text(encoding='utf-8'))
    if '--audit' in argv:
        for name, n in audit():
            print(f'{n:5}  {name}')
        return 0
    new = {m: p for m, p in upstream(ALL_SOURCES if '--all' in argv else SOURCES).items()
           if m not in doc['models'] and m not in doc['aliases']}
    for m, p in sorted(new.items(), key=lambda kv: (kv[1], kv[0])):
        print(f'{p:16} {m}')
    print(f'名单 {len(doc["models"])} 个，上游新出现 {len(new)} 个', file=sys.stderr)
    if '--write' in argv and new:
        doc['models'] = dict(sorted({**doc['models'], **new}.items()))
        CATALOG.write_text(json.dumps(doc, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
