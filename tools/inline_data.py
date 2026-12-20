"""发布时把每页首屏要的数据直接写进它的 HTML（<script type="application/json" id="desk-data">）。

第一次打开时，页面不用等 JS 下载完、再发一轮请求取数据：HTML 一到，数据就在里面。
GitHub Pages 在国内每个请求光等服务器响应就要几秒，这样能省掉一整轮。

- 每页写哪些文件见 web/route-data.json（页面路径 → data/*.json 名），页面 HTML 文件名见 web/seo-routes.json。
- lean_index、bulletin 用 tools/web_data.py 现算（和 data/ 里发布的同一份）。
- data-at 是发布时间。内容没变、时间也不到 REFRESH 就不改文件，免得每 10 分钟的同步都提交一遍页面；
  到了就只更新时间（前端只用 1 小时内的内嵌数据，长时间没人推数据时也要一直能用）。
- 前端（web/src/lib/data.ts）读到 1 小时内的内嵌数据就先用它；10 分钟内的整组不再重复下载。
- 这是加速，不是必需：出错只打印警告、返回 0，不挡数据同步（页面照常联网取数据）。

  python3 tools/inline_data.py <站点目录>   # 站点目录里有 *.html 和 data/（gh-pages 工作区、web/dist）
  python3 tools/inline_data.py <站点目录> --data <数据目录>
"""
import json
import re
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import web_data
import lean_store

ROOT = Path(__file__).resolve().parent.parent
ROUTE_DATA = ROOT / 'web' / 'route-data.json'
SEO = ROOT / 'web' / 'seo-routes.json'
REFRESH = timedelta(minutes=30)
# 内嵌时去掉的、首屏用不上的大字段（tasks.json 的 why 和 lean_ready 占它四成）。前端拿到的是瘦身版，
# 标在 $partial 里：不存进本机，用到时（论文抽屉里的 why）单独取完整的。改页面用到这些字段时要一起改这里。
PARTIAL = {'tasks': ('why', 'lean_ready')}
BLOCK = re.compile(r'\n?<script type="application/json" id="desk-data"[^>]*>.*?</script>', re.S)


def _dump(value) -> str:
    # 放在 <script> 里：把 < 转义，防止数据里的 </script> 提前结束标签。
    return json.dumps(value, ensure_ascii=False, separators=(',', ':')).replace('<', '\\u003c')


def payload(names: list[str], data: Path, cache: dict) -> str:
    out = {}
    for name in names:
        if name not in cache:
            if name == 'lean_index':
                f = data / 'lean.json'
                cache[name] = web_data.lean_index(lean_store.load(f)) if f.exists() else None
            elif name == 'profiles' and not (data / 'profiles.json').exists():
                cache[name] = web_data.profiles(data)
            elif name == 'dashboard' and not (data / 'dashboard.json').exists() and (data / 'ai_usage.json').exists():
                cache[name] = web_data.dashboard_from(data)
            elif name == 'bulletin':
                cache[name] = web_data.bulletin_or_none(data)
            else:
                f = data / (name + '.json')
                cache[name] = json.loads(f.read_text(encoding='utf-8')) if f.exists() else None
        value = cache[name]
        if value is None:
            continue
        drop = PARTIAL.get(name)
        if drop and isinstance(value, list):
            value = [{k: v for k, v in item.items() if k not in drop} if isinstance(item, dict) else item for item in value]
            out.setdefault('$partial', []).append(name)
        out[name] = value
    return _dump(out)


def inject(html: str, body: str, now: str) -> str:
    old = BLOCK.search(html)
    if old:
        m = re.search(r'data-at="([^"]*)"[^>]*>(.*)</script>$', old.group(0), re.S)
        if m and m.group(2) == body:
            try:
                age = datetime.strptime(now, '%Y-%m-%dT%H:%M:%SZ') - datetime.strptime(m.group(1), '%Y-%m-%dT%H:%M:%SZ')
            except ValueError:
                age = REFRESH
            if age < REFRESH:
                return html   # 数据没变、时间也还新：原样保留
        html = BLOCK.sub('', html)
    tag = f'\n<script type="application/json" id="desk-data" data-at="{now}">{body}</script>'
    i = html.rfind('</body>')
    if i < 0:
        return html   # 不是正常页面：不动
    return html[:i] + tag + '\n' + html[i:]


def main(argv: list[str]) -> int:
    try:
        return run(argv)
    except Exception as error:   # 加速而已：出错不挡数据同步
        print(f'::warning::inline_data 失败，页面不带内嵌数据：{error!r}')
        return 0


def run(argv: list[str]) -> int:
    if not argv or len(argv) not in (1, 3) or (len(argv) == 3 and argv[1] != '--data'):
        print(__doc__, file=sys.stderr)
        return 2
    site = Path(argv[0])
    data = Path(argv[2]) if len(argv) == 3 else site / 'data'
    routes = json.loads(ROUTE_DATA.read_text(encoding='utf-8'))['routes']
    known = {r['path'] for r in json.loads(SEO.read_text(encoding='utf-8'))['routes']}
    unknown = set(routes) - known
    if unknown:
        print(f'::warning::web/route-data.json 里有不是正式路由的页面，跳过：{sorted(unknown)}')
    now = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    cache: dict = {}
    for path, names in routes.items():
        if path in unknown:
            continue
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
