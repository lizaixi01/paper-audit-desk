# 前端发布和回滚

`main` 放源码和数据，`gh-pages` 是线上站点。`deploy-web.yml` 发前端，`sync-pages.yml` 同步数据，`cn-mirror.yml` 同步国内镜像，做了什么看工作流文件。

## 发版时要想到的

- 每次同步数据前，按北京时间逐人重算得分，核对贡献榜总分、每日得分、公告栏的本周和上周记录。对不上时保留上次发布的版本。运行 `python3 tools/check_scores.py` 检查仓库，或传入待发布的 `data` 目录检查实际生成的公告。输出 JSON，失败时退出码为 1。
- 装了 Service Worker 的访客，隔几周回来第一次打开跑的还是旧前端，读的却是当前 `data/`。改 `data/*.json` 的格式要让上一版前端也能读：只加字段、不改含义。做不到就先打开急刹车再发版。
- 不要在 Pages 设置里绑定自定义域名：域名会指向 GitHub 海外服务器，绕过国内 CDN。
- 首屏 JS 只有一个文件，是故意的：国内每个请求要等 1–5 秒，别再拆块。

## 急刹车

页面打不开、卡在旧版时，把 `web/sw.json` 的 `enabled` 改成 `false` 发版，访客下次打开会清缓存并注销 Service Worker。修好后改回 `true`。

## 回滚一次前端发布

```bash
git fetch origin && git log --oneline origin/gh-pages -5
git worktree add /tmp/gh-pages origin/gh-pages
git -C /tmp/gh-pages revert --no-edit <部署提交的 sha>
git -C /tmp/gh-pages push origin HEAD:gh-pages
git worktree remove /tmp/gh-pages
```

`gh-pages` 坏了就整个重建（线上会短暂 404）：

```bash
git push origin --delete gh-pages
gh workflow run deploy-web.yml --ref main
gh workflow run sync-pages.yml --ref main
```
