#!/usr/bin/env python3
"""静态检查：6 个页面的本地资源、版本号、导航、重复 id、CSS 括号、方向锚点、
join 分支文案（#branch-<id> 的 h3 名称与 --topic <id>）、vendor 体积。"""
import html
import json
import re
import sys
import urllib.parse
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGES = ["index.html", "join.html", "findings.html", "results.html", "community.html", "user.html"]
VERSION = "34"
errors, warns = [], []


class Page(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.refs, self.ids, self.inline = [], [], []
        self.page = None
        self._script = False

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "body":
            self.page = a.get("data-page")
        if a.get("id"):
            self.ids.append(a["id"])
        for key in ("href", "src"):
            if a.get(key):
                self.refs.append((tag, key, a[key]))
        if tag == "script":
            self._script = True

    def handle_endtag(self, tag):
        if tag == "script":
            self._script = False

    def handle_data(self, data):
        if self._script:
            self.inline.append(data)


_parsed = {}


def parsed(name):
    if name not in _parsed:
        p = Page()
        p.feed((ROOT / name).read_text(encoding="utf-8"))
        _parsed[name] = p
    return _parsed[name]


for name in PAGES:
    path = ROOT / name
    if not path.exists():
        errors.append(f"缺少 {name}")
        continue
    raw = path.read_text(encoding="utf-8")
    p = Page()
    p.feed(raw)

    if p.page != name.split(".")[0]:
        errors.append(f"{name}: data-page={p.page!r}，期望 {name.split('.')[0]!r}")
    if f'page-{p.page}.js' not in raw:
        errors.append(f"{name}: 未引用 page-{p.page}.js")
    if "webawesome@3" in raw or "cdn.jsdelivr.net/npm/@awesome.me" in raw:
        errors.append(f"{name}: 仍然从 CDN 加载 Web Awesome")

    dups = {i for i in p.ids if p.ids.count(i) > 1}
    if dups:
        errors.append(f"{name}: 重复 id {sorted(dups)}")

    for tag, key, ref in p.refs:
        if re.match(r"^(?:[a-z]+:|//|#)", ref, re.I):
            continue
        target = urllib.parse.unquote(re.split(r"[?#]", ref, maxsplit=1)[0])
        if not (ROOT / target).exists():
            errors.append(f"{name}: {tag} {key}={ref!r} 指向不存在的文件")
            continue
        if "#" in ref:
            page_name, frag = ref.split("#", 1)
            page_name = page_name or name
            frag = urllib.parse.unquote(frag)
            if page_name.endswith(".html") and (ROOT / page_name).exists() and frag not in parsed(page_name).ids:
                errors.append(f"{name}: {ref!r} 的锚点 #{frag} 在 {page_name} 里不存在")

    for ref in re.findall(r"(?:href|src)=\"([^\"]+)\"", raw):
        if ref.startswith(("http:", "https:", "//", "#")):
            continue
        q = urllib.parse.parse_qs(urllib.parse.urlsplit(ref).query)
        if q and "v" in q and q["v"] != [VERSION]:
            errors.append(f"{name}: {ref} 版本号不是 v={VERSION}")
        if ref.split("?")[0].endswith((".css", ".js")) and "v=" not in ref:
            errors.append(f"{name}: {ref} 缺少版本号")

    for sel in re.findall(r'data-copy="([^"]+)"', raw):
        if re.fullmatch(r"#[A-Za-z][\w-]*", sel) and sel[1:] not in p.ids:
            errors.append(f"{name}: data-copy={sel!r} 指向不存在的 id")

    for tag in re.findall(r"<(?:script|link)\b[^>]*>", raw):
        if "cdnjs.cloudflare.com" not in tag:
            continue
        if 'integrity="sha384-' not in tag:
            errors.append(f"{name}: cdnjs 资源缺少 sha384 integrity：{tag[:90]}")
        if 'crossorigin="anonymous"' not in tag:
            errors.append(f"{name}: cdnjs 资源缺少 crossorigin=anonymous：{tag[:90]}")

    for other in PAGES:
        if other not in raw and other != name:
            warns.append(f"{name}: 未链接 {other}")


def css_brace_errors(path):
    text = path.read_text(encoding="utf-8")
    depth, i, n = 0, 0, len(text)
    while i < n:
        c = text[i]
        if c == "/" and text.startswith("/*", i):
            end = text.find("*/", i + 2)
            i = n if end < 0 else end + 2
            continue
        if c in "\"'":
            quote = c
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                    continue
                if text[i] == quote:
                    i += 1
                    break
                i += 1
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth < 0:
                return ["多余的 }"]
        i += 1
    return [f"缺少 {depth} 个 }}"] if depth else []


errors.extend(f"site.css: {m}" for m in css_brace_errors(ROOT / "site.css"))


def plain(fragment):
    """去标签、解实体、压空白，用来比较 join 分支里的可见文案。"""
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", fragment)).split())


def branch_bodies(text):
    """join.html 里各 id="branch-<id>" 的 article 内部 HTML，按方向 id 收集。"""
    found = {}
    for m in re.finditer(r'<article\b[^>]*\bid="branch-([^"]+)"[^>]*>(.*?)</article>', text, re.S):
        found.setdefault(m.group(1), []).append(m.group(2))
    return found


dirs_path, join_path = ROOT / "data/directions.json", ROOT / "join.html"
if not dirs_path.exists():
    errors.append("data/directions.json: 缺失，无法校验 join 方向锚点")
elif not join_path.exists():
    pass  # join.html 缺失已在页面循环里报错
else:
    try:
        directions = json.loads(dirs_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as err:
        errors.append(f"data/directions.json: 解析失败：{err}")
        directions = []
    bodies = branch_bodies(join_path.read_text(encoding="utf-8"))
    known = set()
    for direction in directions:
        dir_id = str(direction.get("id", ""))
        known.add(dir_id)
        name = (direction.get("name") or "").strip()
        blocks = bodies.get(dir_id, [])
        if not blocks:
            errors.append(f"join.html: 缺少方向 {dir_id} 的 #branch-{dir_id} 锚点")
            continue
        if len(blocks) > 1:
            errors.append(f"join.html: #branch-{dir_id} 重复出现 {len(blocks)} 次")
            continue
        block = blocks[0]
        heading = re.search(r"<h3[^>]*>(.*?)</h3>", block, re.S)
        heading_text = plain(heading.group(1)) if heading else ""
        if heading_text != name:
            errors.append(f"join.html: #branch-{dir_id} 的 h3 是 {heading_text!r}，directions.json 里是 {name!r}")
        if not re.search(r"--topic\s+" + re.escape(dir_id) + r"(?![\w.-])", plain(block)):
            errors.append(f"join.html: #branch-{dir_id} 里没有 --topic {dir_id}")
    for extra in sorted(set(bodies) - known):
        errors.append(f"join.html: #branch-{extra} 不在 directions.json 的方向列表里")


vendor_js = ROOT / "vendor/webawesome.js"
vendor_css = ROOT / "vendor/webawesome.css"
for f, limit in ((vendor_js, 250_000), (vendor_css, 60_000)):
    if not f.exists():
        errors.append(f"缺少 {f.relative_to(ROOT)}")
    elif f.stat().st_size > limit:
        errors.append(f"{f.relative_to(ROOT)} 体积 {f.stat().st_size} 超过 {limit}")

if (ROOT / "site.js").exists():
    warns.append("site.js 仍在仓库里，确认是否已被 site-core.js 取代")

# <head> 里提前发出的数据请求要和页面脚本 D.start 的列表一致，否则预取白费
for name in PAGES:
    js = ROOT / f"page-{name[:-5]}.js"
    pre = re.search(r"\}\)\((\[[^\]]*\])\);</script>", (ROOT / name).read_text(encoding="utf-8"))
    start = re.search(r"D\.start\((\[[^\]]*\])", js.read_text(encoding="utf-8")) if js.exists() else None
    if not pre or not start:
        errors.append(f"{name}: 缺少 <head> 数据预取或 D.start")
    elif json.loads(pre.group(1).replace("'", '"')) != json.loads(start.group(1).replace("'", '"')):
        errors.append(f"{name}: <head> 预取 {pre.group(1)} 与 D.start {start.group(1)} 不一致")
if not (ROOT / "sw.js").exists():
    errors.append("缺少 sw.js")

# 旧地址跳转：6 个页面的 desk-home 必须一致，留空（不跳）或是 https 地址
homes = {name: re.search(r'<meta name="desk-home" content="([^"]*)">', (ROOT / name).read_text(encoding="utf-8")) for name in PAGES}
if not all(homes.values()):
    errors.append("有页面缺少 <meta name=\"desk-home\">")
else:
    vals = {m.group(1) for m in homes.values()}
    if len(vals) != 1:
        errors.append(f"6 个页面的 desk-home 不一致：{sorted(vals)}")
    elif (v := vals.pop()) and not re.fullmatch(r"https://[a-z0-9.-]+(?:/[^\s\"]*)?", v):
        errors.append(f"desk-home 必须是 https 地址：{v}")

for w in warns:
    print("WARN", w)
for e in errors:
    print("ERR ", e)
print(f"checked {len(PAGES)} pages: {len(errors)} errors, {len(warns)} warnings")
sys.exit(1 if errors else 0)