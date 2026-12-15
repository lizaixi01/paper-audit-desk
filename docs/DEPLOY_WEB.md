# 前端发版：GitHub Pages 的 `gh-pages` 分流

Status: 2026-12-11 起，React 站点与数据分开发布；**2026-12-12 已把线上 Pages 源切到 `gh-pages`，并删除 `main` 根目录的旧静态站文件**（见第 3 节）。

## 1. 两条发布线

| 分支 | 内容 | 谁维护 |
|---|---|---|
| `main` | `data/`、`reports/`、`badges/`、`prompt/`、`web/` 源码、文档 | 机器人 / 维护者 |
| `gh-pages` | 线上站点：`web/dist` 的页面（6 条正式路由各一份 `.html`，`lean.html`、`recommend.html` 两个旧地址跳转页，`404.html`、`sitemap.xml`、`robots.txt`）与 `assets/` + `data/`、`reports/`、`badges/`、`scripts/` + `prompt/`、`join-zh.txt`、`tools/desk.py`、`tools/lean_check.py`、`icon.svg`、`.nojekyll` | 下面三个工作流 |

工作流分工：

- **`deploy-web.yml`**：只在 `web/**` 合入 `main` 时跑（也可手动 `workflow_dispatch`）。
  `pnpm --dir web install --frozen-lockfile` → `pnpm --dir web build`（最后一步是 `prerender`）→ 用 `web/dist` 覆盖 `gh-pages` 的页面与 `assets/`。
  `gh-pages` 不存在时用 orphan 分支创建，并把 `main` 的 `data/`、`reports/`、`badges/`、`scripts/`、`prompt/`、`join-zh.txt`、`tools/desk.py`、`tools/lean_check.py`、`.nojekyll` 复制过去，并用 `tools/web_data.py` 生成 `data/lean_index.json`、`lean_detail.json`、`lean_list.json`，第一版就有数据和报告（单独下载的 `desk.py` 的 `lean-check` 从网站取它）；`icon.svg` 由 `web/dist` 提供（`web/public/icon.svg`）。
  之后每次发布先删掉 `gh-pages` 根目录的所有 `*.html`，再整体复制 `web/dist`：6 份正式路由页、`lean.html`/`recommend.html` 两个跳转页、`404.html`、`sitemap.xml`、`robots.txt` 一起更新，不会残留上一版路由页；`data/` 等其余内容**保留**，旧静态站的 `site.css`、`site-core.js`、`page-*.js`、`vendor/` 继续清理。
  `web/dist/sw.js`（`web/scripts/sw.mjs` 构建时生成，见下文「Service Worker」）必须存在，缺失时发布直接失败。
  push 被别的 job 抢先时自动重试 5 次。
- **`sync-pages.yml`**：`desk`、`lean` 机器人跑完后（`workflow_run`）、每 10 分钟、手动触发。
  把 `main` 的 `data/`、`reports/`、`badges/`、`scripts/`、`prompt/`、`join-zh.txt`、`tools/desk.py`、`tools/lean_check.py` 整体替换到 `gh-pages`，**不运行 Vite**，不动页面、`assets/` 与 `icon.svg`（图标属于前端产物）。
  同时用 `python3 tools/web_data.py` 从 `data/lean.json` 生成网页读的三份瘦身数据：`data/lean_index.json`（论文页列表：每份形式化的编号、论文、提交者，每条命题的状态和后端算好的「Lean 确认」进展，判定用 `ci.published` / `ci.lean_confirmed`，压缩后约 45KB）、`data/lean_detail.json`（命题标题、白话说明、跳过的结论，约 2MB，论文页等列表出来后在后台取）、`data/lean_list.json`（看板要的全部状态字段，约 0.9MB）；`lean.json`（压缩后约 9MB）原样保留给 `desk.py`。另从 `tasks`、`lean_credits`、`findings`、`activity`、`overview` 里挑出公告栏要的行和字段，生成 `data/bulletin.json`（十几 KB；出错只打警告）。`main` 上没有这几份，本地 `vite dev/preview` 现场生成；前端取不到时依次退回 `lean_list.json`、`lean.json`。
- **`cn-mirror.yml`**：`deploy-web` 或 `sync-pages` 成功后、每 10 分钟、手动触发，把 `gh-pages` 内容增量同步到国内对象存储（见 [CN_MIRROR.md](CN_MIRROR.md)）。

> **为什么不用 `on: push` 同步？** GitHub 用 `GITHUB_TOKEN` 推送的提交不会触发 `push` 工作流（防止递归）。
> 所以数据同步靠 `workflow_run`（机器人跑完）+ `schedule`（定时兜底），不要给 `sync-pages` 加 `push` 触发器。

数据更新不会触发前端构建，符合「数据与展示解耦」的约定。

### SEO / 静态预渲染

`pnpm --dir web build` 的最后一步 `web/scripts/prerender.mjs` 按 `web/seo-routes.json` 为 6 条正式路由各生成一份静态 HTML（`index.html`、`join.html`、`findings.html`、`results.html`、`community.html`、`user.html`），每页有独立的 title、description、canonical、OG/Twitter、JSON-LD 和一段可读摘要；已并入其它页面的旧地址 `/lean`、`/recommend` 另生成 `lean.html`、`recommend.html` 两个 `noindex` 跳转页（有 query 时原样带过去）；同时生成 `404.html`（`noindex`）、`sitemap.xml`、`robots.txt`。GitHub Pages 对 `/join` 这类路径直接返回 `join.html`，不执行 JS 的爬虫与社交预览也能拿到内容，应用启动后照常接管。

- **不能只靠 SPA**：只发一份空壳 `index.html` 时所有页面共用一个标题，不执行 JS 的抓取只看得到模板；静态预渲染让每个 URL 有自己的 title、description 与 canonical。
- **`sitemap.xml` 需要人工提交**：在 Google Search Console / Bing Webmaster Tools 里提交 `https://lizaixi01.github.io/paper-audit-desk/sitemap.xml`，发布流程不会自动提交。
- **`robots.txt` 只在站点根生效**：GitHub Pages 项目站的根是 `https://lizaixi01.github.io/paper-audit-desk/robots.txt`；`https://lizaixi01.github.io/robots.txt` 属于 github.io 根域，不由我们控制。国内镜像挂在自定义域名根目录时，镜像的 `robots.txt` 才在域名根生效。
- **Cloudflare 镜像**：同一份 `dist` 挂在站点根路径；`cloudflare/functions/[[path]].js` 把没带 `/paper-audit-desk` 前缀的请求补一次前缀、已带前缀的原样转发，转发时保留 query；上游 301/302 的 `Location` 按访客进来时的形态改写，不把人带回 github.io。canonical/OG 仍指 `github.io`，镜像不会被当成另一个站收录。镜像不存内容，只有 `cloudflare/` 下的代码变了才需要重跑 `cloudflare` 工作流。

## 2. 第一次发布 `gh-pages`

1. **确认 Actions 有写权限**：仓库 Settings → Actions → General → Workflow permissions 选 **Read and write permissions**。
   否则 `GITHUB_TOKEN` 推不了 `gh-pages`，`deploy-web` 会在 push 时报 403。
2. **手动跑一次前端发版**（首次必须手动跑一次，之后只在 `web/**` 变化时自动跑）：

   ```bash
   gh workflow run deploy-web.yml --ref main
   gh run list --workflow deploy-web.yml --limit 1
   ```

   首次会创建 orphan 的 `gh-pages`。检查分支和首页：

   ```bash
   gh api repos/lizaixi01/paper-audit-desk/branches/gh-pages --jq .commit.sha
   gh api 'repos/lizaixi01/paper-audit-desk/contents/index.html?ref=gh-pages' --jq .path
   ```

3. **检查首次创建时自动复制的静态内容**（`deploy-web` 已从 `main` 复制 `data/`、`reports/`、`badges/`、`prompt/`、`join-zh.txt`、`tools/desk.py`、`tools/lean_check.py` 等，不需要手动 seed）：

   ```bash
   gh api 'repos/lizaixi01/paper-audit-desk/contents/join-zh.txt?ref=gh-pages' --jq .path
   gh api 'repos/lizaixi01/paper-audit-desk/contents/prompt/lean-zh.md?ref=gh-pages' --jq .path
   gh api 'repos/lizaixi01/paper-audit-desk/contents/tools/desk.py?ref=gh-pages' --jq .path
   ```

   这些内容后续由 `sync-pages` 维护（每 10 分钟或机器人跑完后），不需要手动复制；`deploy-web` 的首次 seed 只是为了第一版不缺文件。

4. **同步一次数据**并检查：

   ```bash
   gh workflow run sync-pages.yml --ref main
   gh api 'repos/lizaixi01/paper-audit-desk/contents/data/overview.json?ref=gh-pages' --jq .sha
   ```

5. **（可选）同步一次国内镜像**：`gh workflow run cn-mirror.yml --ref main`。没有配置 secrets 时工作流会跳过，不报错。

## 3. 把 Pages Source 切到 `gh-pages`（需要仓库 admin）

> **已执行（2026-12-12）**：线上 Pages 源现在是 `gh-pages` / `/`。下面是记录下来的操作步骤，回滚见第 4 节。

先看当前设置：

```bash
gh api repos/lizaixi01/paper-audit-desk/pages --jq '{branch: .source.branch, path: .source.path, status: .status, url: .html_url}'
```

切换（Pages 已启用用 `PUT`）：

```bash
gh api -X PUT repos/lizaixi01/paper-audit-desk/pages \
  -f 'source[branch]=gh-pages' -f 'source[path]=/' -f 'build_type=legacy'
```

如果 Pages 还没启用，用 `POST`（已启用时返回 409，改用上面的 `PUT`）：

```bash
gh api -X POST repos/lizaixi01/paper-audit-desk/pages \
  -f 'source[branch]=gh-pages' -f 'source[path]=/' -f 'build_type=legacy'
```

等 Pages 构建完成，再确认线上：

```bash
gh api repos/lizaixi01/paper-audit-desk/pages/builds/latest --jq '{status: .status, commit: .commit}'
curl -fsSI https://lizaixi01.github.io/paper-audit-desk/ | head -1
curl -fsS  https://lizaixi01.github.io/paper-audit-desk/ | grep -o 'Paper Audit Desk' | head -1
```

- **不要绑定自定义域名**：国内访问走自己的域名 + CDN（[CN_MIRROR.md](CN_MIRROR.md)），绑定后域名会指向 GitHub 海外服务器。
- 切换当天已删除 `main` 根目录的旧静态站（`index.html`、`community/findings/join/results/user.html`、`site-core.js`、`site.css`、`page-*.js`、`sw.js`、`vendor/`、根目录 `icon.svg`）以及 `tools/check_site.py`、`tools/bump_version.py`、`tools/build_vendor.mjs`；`pr.yml` 不再跑静态站检查。旧地址仍可用：旧 `#/…`、旧 `.html` 和旧页内锚点由 `web/index.html` 的内联脚本在启动时改写成正式路径，地址栏不留 `#`；构建期也已生成同名静态页（`join.html` 等），GitHub Pages 直接返回。
- 图标只由 `web/public/icon.svg` 随前端发布；之前 `sync-pages` 会同步根目录的旧图标把它盖掉，现已从两条工作流里移除。

## 4. 回滚

### 4.1 回滚到旧站（`main` / `/`）

```bash
gh api -X PUT repos/lizaixi01/paper-audit-desk/pages \
  -f 'source[branch]=main' -f 'source[path]=/' -f 'build_type=legacy'
```

### 4.2 回滚一次前端发布（保持 Pages 指向 `gh-pages`）

```bash
git fetch origin
git log --oneline origin/gh-pages -5          # 找到要回滚的部署提交
git worktree add /tmp/gh-pages origin/gh-pages
git -C /tmp/gh-pages revert --no-edit <部署提交的 sha>
git -C /tmp/gh-pages push origin HEAD:gh-pages
git worktree remove /tmp/gh-pages
```

部署提交只包含页面与 `assets/`，revert 不会动 `data/` 等后续 sync 提交。也可以直接重跑 `deploy-web`，用当前 `main` 的 `web/` 重新构建。

### 4.3 彻底重建 `gh-pages`

```bash
git push origin --delete gh-pages             # 线上会短暂 404
gh workflow run deploy-web.yml --ref main     # 重新 orphan 创建，自动复制静态内容并发布前端
gh workflow run sync-pages.yml --ref main     # 再同步一次最新数据
```

## 5. 注意

- `gh-pages` 同时有 `deploy-web` 和 `sync-pages` 在写；两边都带 fetch + 重试 5 次的循环，冲突时后到的一次会重算再推。
- `deploy-web` 只监听 `web/**`：改 `data/`、`reports/` 不会重建前端；改 `web/` 也不会等数据。
- GitHub Pages 对 HTML 有约 10 分钟缓存：数据经 `sync-pages` 后最迟 10 分钟生效。数据 `fetch` 带 `no-cache`：每次向服务器核对，没变时回 304 不重新下载。
- 回访秒开（`web/src/lib/store.ts`）：每组数据（一次 `useData` 要的几个文件）取到后，原始文件存进访客浏览器的 IndexedDB（库 `paper-audit-desk-data`）；互相依赖算数字的文件必须同一次取齐才存，只有可以晚到的大文件（`useData` 的 `late`，如论文页的 lean）没取到时沿用上次存的版本，其余照存新的（断线、中途离开页面也不白下）。下次打开同一组、会话内还没有数据时，先显示这组旧数据，网络到了再替换；断网时继续显示，并提示「下面是某时存在本机的数据」和重试。快照**不随前端发版作废**（线上数据本来就和前端分开发布，前端本来就要能读旧一点的数据）；只有数据格式改得让旧文件会把新代码弄坏时，才把 `store.ts` 的 `FORMAT` 加一，旧快照整批丢掉。读取限时 1.5 秒。
- `pr.yml` 的 frontend job 用 Node 24 + pnpm 跑 `install`、单测、`build` 和 `node tools/smoke_frontend.mjs`；`python` job 保留 `py_compile` 与单元测试（`check_site.py` 已随旧站移除）。

## 首屏内嵌数据（第一次打开少等一轮）

`tools/inline_data.py` 在发布时（`sync-pages` 每次同步数据后、`deploy-web` 复制完前端后）把每页首屏要的 `data/*.json` 写进该页 HTML 的 `<script type="application/json" id="desk-data" data-at="发布时间">`。每页写哪些见 `web/route-data.json`（改页面的 `useData` 时一起改）；`lean_index`、`bulletin` 用 `tools/web_data.py` 现算；`bulletin`（公告栏）每页都带，点开当场有内容。数据没变且 `data-at` 不到 30 分钟的页面不改文件；到了只更新时间。它只是加速：出错只打警告，不挡数据同步。

前端（`web/src/lib/data.ts` 的 `readInline`）：
- `data-at` 在 1 小时内才用；更旧的（Service Worker 缓存的旧页面里的）不用，照常走本机 IndexedDB 和联网。读完就从页面上删掉这段。
- 一组（一次 `useData`）里非 late 的数据都是内嵌的、且 `data-at` 在 10 分钟内，这一组就不再下载；否则整组照常联网，免得一组里新旧混用算数字。代价：这 10 分钟里重进页面、点重试不向服务器核对，数据最多旧 10 分钟加 GitHub Pages 的发布延迟（原来每次都核对）。
- 用过的内嵌数据也存进本机（回访秒开），存下的时间记成它的 `data-at`，断网提示不会说成更新。

- `tasks.json` 内嵌的是瘦身版：去掉首屏用不上的 `why`、`lean_ready`（`inline_data.py` 的 `PARTIAL`，标在 `$partial` 里）。瘦身版不存进本机；论文抽屉要 `why` 时单独取完整的 `tasks.json`。页面以后要用这些字段，要一起改 `PARTIAL`。

代价：带数据的页面 HTML 压缩后 140–230KB，首页约 33KB。原来这些数据在各页之间靠浏览器 HTTP 缓存共用，现在每次整页打开都随 HTML 再下一遍；gh-pages 每次数据变化也多提交几份带数据的 HTML。

## Service Worker（回访秒开网页本身）

`web/scripts/sw.mjs` 在 `pnpm build` 最后一步生成 `dist/sw.js`（模板 `web/scripts/sw-template.js`），网页在生产环境注册它（`web/src/lib/sw.ts`；开发服务器、离线快照不注册）。

- 只管网页本身：各正式路由的 HTML 和 `assets/` 下的文件。`data/`、`reports/`、`tools/` 等一律不碰，回访的旧数据由 IndexedDB 负责（上文「回访秒开」）。
- 按版本整体安装：install 时取齐这一版的全部 JS/CSS，再取正开着的页面，核对页面引用的 `assets/` 都在缓存里，缺一个就安装失败，浏览器继续用上一版或直接联网。其余页面第一次打开时取到、核对是这一版后再存（页面内嵌首屏数据，几百 KB 一个，不一次全下）。
- 页面缓存优先。同一版里不在后台重取页面（省流量）；页面里内嵌的数据旧了，网页自己改用本机和联网的数据。新一版靠浏览器检查 `sw.js`（`updateViaCache: 'none'`）发现，装好后**下次打开**生效：发版后访客要多打开一次才看到新版。
- `assets/` 缓存优先（文件名带哈希）；字体等按需取到再进缓存。只保留最近两版缓存，切版时还开着的旧页面仍取得到旧文件（发版会删掉服务器上的旧 assets）。
- 激活时删掉旧站留下的 `desk-*` 缓存。
- 页面引用的 `assets/` 都要在预缓存里（现在只有 JS/CSS）：以后在 HTML 里加字体、图片的 preload，要一起加进 `scripts/sw.mjs` 的预缓存，否则每次都装不上（不坏页面，只是没有秒开）。

**限制**：作用范围是 `/paper-audit-desk/`。Cloudflare 镜像（`*.pages.dev`）从站点根访问的 `/join`、`/results` 不在范围内，用不上秒开（照常联网，功能不受影响）。

**兼容要求（重要）**：有了 Service Worker，隔几周回来的访客第一次打开跑的仍是几周前的前端 JS，读的却是当前的 `data/`（数据由 `sync-pages` 独立发布）。所以改 `data/*.json` 或 `tools/web_data.py` 输出格式时，要让**上一版前端也能读**（只加字段、不改含义）；做不到就在那次发版前先打开急刹车。反方向（新前端读旧一点的数据）原来就要保证。

**急刹车**：service worker 出问题（页面打不开、卡在旧版）时，把 `web/sw.json` 的 `enabled` 改成 `false` 发版。发布的 `sw.js` 换成 `web/scripts/sw-off.js`：访客下次打开时清掉本站缓存、注销 service worker 并刷新一次页面（只在真清掉了缓存时刷新，不会来回刷）；网页也不再注册。修好后改回 `true` 再发版。

本地验证过：装好后整个浏览器断网，论文页、贡献榜照常打开（冒烟 `service worker` 套件）；发新版后第一次打开仍是旧版、第二次是新版；急刹车发版后打开一次即注销并清空缓存。

## 首屏 JS/CSS 只有两个文件

国内访问 GitHub Pages，每个请求都要先等 1–5 秒，而且时快时慢；页面要等所有 JS 到齐才能显示，文件越多越容易碰上一个特别慢的。所以 `web/vite.config.ts` 不再把 React、KaTeX 拆成单独的块，首屏只有 `index-*.js` 和 `index-*.css`。报告的 Markdown 渲染（marked + DOMPurify）在打开论文抽屉时才下载。

