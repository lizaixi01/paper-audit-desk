"""发布时把每页首屏要的数据直接写进它的 HTML（<script type="application/json" id="desk-data">）。

第一次打开时，页面不用等 JS 下载完、再发一轮请求取数据：HTML 一到，数据就在里面。
GitHub Pages 在国内每个请求光等服务器响应就要几秒，这样能省掉一整轮。

- 每页写哪些文件见 web/route-data.json（页面路径 → data/*.json 名），页面 HTML 文件名见 web/seo-routes.json。
- lean_index 用 tools/web_data.py 现算（和 data/lean_index.json 同一份）。
- 内容没变就不改文件（保留原来的时间），免得每 10 分钟的同步都改一遍页面。
- 前端（web/src/lib/data.ts）读到内嵌数据就先用它；生成时间在 10 分钟内的不再重复下载。

  python3 tools/inline_data.py <站点目录>   # 站点目录里有 *.html 和 data/（gh-pages 工作区、web/dist）
  python3 tools/inline_data.py <站点目录> --data <数据目录>
"""
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

import web_data

ROOT = Path(__file__).resolve().parent.parent
ROUTE_DATA = ROOT / 'web' / 'route-data.json'
SEO = ROOT / 'web' / 'seo-routes.json'
BLOCK = re.compile(r'\n?<script type="application/json" id="desk-data"[^>]*>.*?</script>', re.S)


def _dump(value) -> str:
    # 放在 <script> 里：把 < 转义，防止数据里的 </script> 提前结束标签。
    return json.dumps(value, ensure_ascii=False, separators=(',', ':')).replace('<', '\\u003c')


def payload(names: list[str], data: Path, cache: dict) -> str:
    out = {}
    for name in names:
        if name not in cache:
            if name == 'lean_index':
                cache[name] = web_data.lean_index(json.loads((data / 'lean.json').read_text(encoding='utf-8')))
            else:
                f = data / (name + '.json')
                cache[name] = json.loads(f.read_text(encoding='utf-8')) if f.exists() else None
        if cache[name] is not None:
            out[name] = cache[name]
    return _dump(out)


def inject(html: str, body: str, now: str) -> str:
    old = BLOCK.search(html)
    if old:
        m = re.search(r'>(.*)</script>$', old.group(0), re.S)
        if m and m.group(1) == body:
            return html   # 数据没变：原样保留（连同原来的时间）
        html = BLOCK.sub('', html)
    tag = f'\n<script type="application/json" id="desk-data" data-at="{now}">{body}</script>'
    i = html.rfind('</body>')
    if i < 0:
        raise ValueError('页面没有 </body>')
    return html[:i] + tag + '\n' + html[i:]


def main(argv: list[str]) -> int:
    if not argv or len(argv) not in (1, 3) or (len(argv) == 3 and argv[1] != '--data'):
        print(__doc__, file=sys.stderr)
        return 2
    site = Path(argv[0])
    data = Path(argv[2]) if len(argv) == 3 else site / 'data'
    routes = json.loads(ROUTE_DATA.read_text(encoding='utf-8'))['routes']
    known = {r['path'] for r in json.loads(SEO.read_text(encoding='utf-8'))['routes']}
    unknown = set(routes) - known
    if unknown:
        print(f'web/route-data.json 里有不是正式路由的页面：{sorted(unknown)}', file=sys.stderr)
        return 1
    now = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    cache: dict = {}
    for path, names in routes.items():
        page = site / ((path or 'index') + '.html')
        if not page.exists():
            print(f'跳过：{page} 不存在')
            continue
        html = page.read_text(encoding='utf-8')
        new = inject(html, payload(names, data, cache), now)
        if new != html:
            page.write_text(new, encoding='utf-8')
            print(f'{page.name}: 内嵌 {len(names)} 份数据，{len(new.encode()) // 1024} KB')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
