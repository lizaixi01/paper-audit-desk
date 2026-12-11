# 前端发版：GitHub Pages 的 `gh-pages` 分流

Status: 2026-12-11 起，React 站点与数据分开发布。**本仓库的线上 Pages 设置仍指向 `main /`（旧静态站），切换需要仓库管理员手动执行，见第 3 节。**

## 1. 两条发布线

| 分支 | 内容 | 谁维护 |
|---|---|---|
| `main` | `data/`、`reports/`、`badges/`、`prompt/`、`web/` 源码、旧静态前端（切换前保留） | 机器人 / 维护者 |
| `gh-pages` | 线上站点：`web/dist` 的页面与 `assets/` + `data/`、`reports/`、`badges/`、`scripts/` + `prompt/`、`join-zh.txt`、`tools/desk.py`、`icon.svg`、`.nojekyll` | 下面三个工作流 |

工作流分工：

- **`deploy-web.yml`**：只在 `web/**` 合入 `main` 时跑（也可手动 `workflow_dispatch`）。
  `pnpm --dir web install --frozen-lockfile` → `pnpm --dir web build` → 用 `web/dist` 覆盖 `gh-pages` 的页面与 `assets/`。
  `gh-pages` 不存在时用 orphan 分支创建，并把 `main` 的 `data/`、`reports/`、`badges/`、`scripts/`、`prompt/`、`join-zh.txt`、`tools/desk.py`、`icon.svg`、`.nojekyll` 复制过去，第一版就有数据和报告。
  之后每次发布**保留**这些内容，并清掉旧静态站的根目录文件（`index.html`、`site.css`、`site-core.js`、`page-*.js`、`vendor/`）避免残留。
  `web/dist/sw.js`（`web/public/sw.js` 的自毁式 service worker，旧访客靠它清缓存并退出旧壳）必须存在，缺失时发布直接失败。
  push 被别的 job 抢先时自动重试 5 次。
- **`sync-pages.yml`**：`desk`、`lean` 机器人跑完后（`workflow_run`）、每 10 分钟、手动触发。
  把 `main` 的 `data/`、`reports/`、`badges/`、`scripts/`、`prompt/`、`join-zh.txt`、`tools/desk.py`、`icon.svg` 整体替换到 `gh-pages`，**不运行 Vite**，不动页面与 `assets/`。
- **`cn-mirror.yml`**：`deploy-web` 或 `sync-pages` 成功后、每 10 分钟、手动触发，把 `gh-pages` 内容增量同步到国内对象存储（见 [CN_MIRROR.md](CN_MIRROR.md)）。

> **为什么不用 `on: push` 同步？** GitHub 用 `GITHUB_TOKEN` 推送的提交不会触发 `push` 工作流（防止递归）。
> 所以数据同步靠 `workflow_run`（机器人跑完）+ `schedule`（定时兜底），不要给 `sync-pages` 加 `push` 触发器。

数据更新不会触发前端构建，符合「数据与展示解耦」的约定。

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

3. **检查首次创建时自动复制的静态内容**（`deploy-web` 已从 `main` 复制 `data/`、`reports/`、`badges/`、`prompt/`、`join-zh.txt`、`tools/desk.py` 等，不需要手动 seed）：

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

> 这一步会改变线上发布路径。**本期不自动执行**，等维护者确认 `gh-pages` 内容完整后再手动做。

先看当前设置（现在是 `main` / `/`）：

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
- 切换后 `main` 根目录的旧 `index.html`、`page-*.js` 等不再上线，但文件仍保留，`tools/check_site.py` 也仍检查它们；删除它们要另行确认（见 [spec](specs/brand-react/spec.md) 的风险节）。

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
- GitHub Pages 对 HTML 有约 10 分钟缓存：数据经 `sync-pages` 后最迟 10 分钟生效（`fetch` 带 `no-store`）。
- `pr.yml` 的 frontend job 用 Node 24 + pnpm 跑 `install`、`build` 和 `node tools/smoke_frontend.mjs`；`python` job 保留 `py_compile`、单元测试与 `check_site.py`。
