"""发布时把每页首屏要的数据直接写进它的 HTML（<script type="application/json" id="desk-data">）。

第一次打开时，页面不用等 JS 下载完、再发一轮请求取数据：HTML 一到，数据就在里面。
GitHub Pages 在国内每个请求光等服务器响应就要几秒，这样能省掉一整轮。

- 每页写哪些文件见 web/route-data.json（页面路径 → data/*.json 名），页面 HTML 文件名见 web/seo-routes.json。
- lean_index、bulletin 用 tools/web_data.py 现算（和 data/ 里发布的同一份）。
- data-at 是发布时间。内容没变、时间也不到 REFRESH 就不改文件，免得每次同步都提交一遍页面；
  到了就只更新时间，兼容只读 1 小时内首屏数据的旧页面。
- 正式发布使用 --publish。同一份内容同时写入 HTML 和 data/views/，校验码见 data/views.json。
  前端只轮询这个小文件，内容变动才取当前页的整组数据。缺失或出错就保留上一次发布。
- 默认模式兼容旧站和本地预览，出错只打印警告。

  python3 tools/inline_data.py <站点目录>   # 站点目录里有 *.html 和 data/（gh-pages 工作区、web/dist）
  python3 tools/inline_data.py <站点目录> --data <数据目录>
"""
import hashlib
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


# 限定到当前页。加入页只算各方向余量，展开推荐表单或全站搜索会另取完整目录。
POOL_FIELDS = {'id', 'topic', 'skip_reports'}
MATRIX_FIELDS = POOL_FIELDS | {'title', 'year', 'citations', 'spotlight'}
PAPER_FIELDS = MATRIX_FIELDS | {'preprint', 'venue', 'venue_short', 'venue_year', 'doi', 'field', 'accepted'}
POOL_CLAIM = {'status', 'user', 'leads'}
SCORE_FIELDS = {'user', 'kind', 'source', 'points', 'count'}
# 看板只列问题论文，论文页只标记证据链接。证据全文仍随问题页整批发布。
VIEW_FIELDS = {
    'join': {'tasks': POOL_FIELDS, 'claims': POOL_CLAIM},
    'dashboard': {'tasks': MATRIX_FIELDS, 'claims': POOL_CLAIM, 'findings': {'paper', 'paper_title', 'title', 'model'}},
    'results': {'tasks': PAPER_FIELDS, 'claims': POOL_CLAIM, 'findings': {'paper', 'source'}},
    'findings': {'tasks': MATRIX_FIELDS, 'claims': POOL_CLAIM},
    # 榜单只用计分项，个人页还要按论文显示进度和推荐。保留原记录顺序和数值，积分不在此重算。
    'community': {'lean_credits': SCORE_FIELDS},
    'user': {'lean_credits': SCORE_FIELDS | {'paper', 'total', 'finished', 'complete'}},
}


def payload(names: list[str], data: Path, cache: dict, route: str = '') -> str:
    for name in names:
        if name not in cache:
            if name == 'lean_index' and not (data / 'lean_index.json').exists():
                f = data / 'lean.json'
                cache[name] = web_data.lean_index(lean_store.load(f)) if f.exists() else None
            elif name == 'profiles' and not (data / 'profiles.json').exists():
                cache[name] = web_data.profiles(data)
            elif name == 'dashboard' and not (data / 'dashboard.json').exists() and (data / 'ai_usage.json').exists():
                cache[name] = web_data.dashboard_from(data)
            elif name == 'bulletin' and not (data / 'bulletin.json').exists():
                cache[name] = web_data.bulletin_or_none(data)
            else:
                f = data / (name + '.json')
                cache[name] = json.loads(f.read_text(encoding='utf-8')) if f.exists() else None
    # 问题页的全站检索仍需完整论文目录。只有证据中的论文会展示发表标记。
    evidence = set()
    if route == 'findings':
        evidence = {row['paper'] for name in ('findings', 'lean_queue')
                    for row in cache.get(name) or [] if row.get('paper')}
    out = {}
    for name in names:
        value = cache[name]
        if value is None:
            continue
        keep = VIEW_FIELDS.get(route, {}).get(name)
        drop = PARTIAL.get(name, ())
        if (drop or keep) and isinstance(value, (list, dict)):
            def slim(item):
                if not isinstance(item, dict):
                    return item
                fields = PAPER_FIELDS if name == 'tasks' and item.get('id') in evidence else keep
                return {k: v for k, v in item.items() if k not in drop and (fields is None or k in fields)}
            value = ({key: slim(item) for key, item in value.items()} if isinstance(value, dict)
                     else [slim(item) for item in value])
            out.setdefault('$partial', []).append(name)
        out[name] = value
    # 展开时才下载的明细也要符合首页显示的版本。原始开发目录没有派生的 lean_detail。
    detail = {'user': 'progress', 'results': 'lean_detail'}.get(route)
    if detail:
        path = data / (detail + '.json')
        if path.is_file():
            out['$details'] = {detail: hashlib.sha256(path.read_bytes()).hexdigest()}
    return _dump(out)


def inject(html: str, body: str, now: str, attrs: str = '') -> str:
    old = BLOCK.search(html)
    if old:
        m = re.search(r'data-at="([^"]*)"[^>]*>(.*)</script>$', old.group(0), re.S)
        if m and m.group(2) == body and f'data-at="{m.group(1)}"{attrs}>' in old.group(0):
            try:
                age = datetime.strptime(now, '%Y-%m-%dT%H:%M:%SZ') - datetime.strptime(m.group(1), '%Y-%m-%dT%H:%M:%SZ')
            except ValueError:
                age = REFRESH
            if age < REFRESH:
                return html   # 数据没变、时间也还新：原样保留
        html = html[:old.start()] + html[old.end():].removeprefix('\n')
    tag = f'\n<script type="application/json" id="desk-data" data-at="{now}"{attrs}>{body}</script>'
    i = html.rfind('</body>')
    if i < 0:
        return html   # 不是正常页面：不动
    return html[:i] + tag + '\n' + html[i:]


def main(argv: list[str]) -> int:
    try:
        if '--publish' in argv:
            return run([arg for arg in argv if arg != '--publish'], publish=True)
        return run(argv)
    except Exception as error:
        if '--publish' in argv:
            print(f'::error::首屏数据不完整，终止发布：{error!r}', file=sys.stderr)
            return 1
        print(f'::warning::inline_data 失败，页面不带内嵌数据：{error!r}')
        return 0


def run(argv: list[str], publish: bool = False) -> int:
    if not argv or len(argv) not in (1, 3) or (len(argv) == 3 and argv[1] != '--data'):
        print(__doc__, file=sys.stderr)
        return 2
    site = Path(argv[0])
    data = Path(argv[2]) if len(argv) == 3 else site / 'data'
    routes = json.loads(ROUTE_DATA.read_text(encoding='utf-8'))['routes']
    known = {r['path'] for r in json.loads(SEO.read_text(encoding='utf-8'))['routes']}
    unknown = set(routes) - known
    if publish and known != set(routes):
        raise ValueError('正式页面和数据配置不一致')
    if unknown:
        print(f'::warning::web/route-data.json 里有不是正式路由的页面，跳过：{sorted(unknown)}')
    now = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    cache: dict = {}
    views = {}
    folder = site / 'data' / 'views'
    if publish:
        folder.mkdir(parents=True, exist_ok=True)
    for path, names in routes.items():
        if path in unknown:
            continue
        page = site / ((path or 'index') + '.html')
        if not page.exists() and not publish:
            print(f'跳过：{page} 不存在')
            continue
        html = page.read_text(encoding='utf-8')
        # sync-pages 可能先于前端发版，旧页面继续使用原格式。
        versioned = publish and '<meta name="desk-entry"' in html
        body = payload(names, data, cache, path if versioned else '')
        attrs = ''
        if publish:
            missing = [name for name in names if cache[name] is None]
            if data == site / 'data':
                required = [*names, 'lean_detail', 'progress']
                missing = [n for n in required if n in missing or not (data / (n + '.json')).is_file()]
            if missing or '</body>' not in html:
                raise ValueError(f'{page.name} 缺失数据或页面不完整 {missing}')
            if path == 'dashboard' and cache['dashboard']['updated'] != cache['overview']['updated']:
                raise ValueError('看板和总览不属于同一批数据')
        if versioned:
            digest = hashlib.sha256(body.encode()).hexdigest()
            attrs = f' data-page="{page.stem}" data-rev="{digest}"'
            (folder / (page.stem + '.json')).write_text(body, encoding='utf-8')
        new = inject(html, body, now, attrs)
        if versioned:
            stamp = re.search(r'id="desk-data" data-at="([^"]+)"', new).group(1)
            views[page.stem] = dict(at=stamp, rev=digest)
        if new != html:
            page.write_text(new, encoding='utf-8')
            print(f'{page.name}: 内嵌 {len(names)} 份数据，{len(new.encode()) // 1024} KB')
    if views:
        if len(views) != len(routes):
            raise ValueError('首屏页面版本不一致')
        (folder.parent / 'views.json').write_text(_dump(views), encoding='utf-8')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
