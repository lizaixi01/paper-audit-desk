#!/usr/bin/env python3
"""静态检查：4 个页面的本地资源、版本号、导航、重复 id、vendor 体积。"""
import re
import sys
import urllib.parse
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGES = ["index.html", "join.html", "findings.html", "results.html", "community.html"]
VERSION = "19"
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

    for other in PAGES:
        if other not in raw and other != name:
            warns.append(f"{name}: 未链接 {other}")


vendor_js = ROOT / "vendor/webawesome.js"
vendor_css = ROOT / "vendor/webawesome.css"
for f, limit in ((vendor_js, 250_000), (vendor_css, 60_000)):
    if not f.exists():
        errors.append(f"缺少 {f.relative_to(ROOT)}")
    elif f.stat().st_size > limit:
        errors.append(f"{f.relative_to(ROOT)} 体积 {f.stat().st_size} 超过 {limit}")

if (ROOT / "site.js").exists():
    warns.append("site.js 仍在仓库里，确认是否已被 site-core.js 取代")

for w in warns:
    print("WARN", w)
for e in errors:
    print("ERR ", e)
print(f"checked {len(PAGES)} pages: {len(errors)} errors, {len(warns)} warnings")
sys.exit(1 if errors else 0)