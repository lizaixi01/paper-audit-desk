# Cloudflare 镜像

`https://<项目名>.pages.dev/` 原样转发 `https://lizaixi01.github.io/paper-audit-desk/`。
镜像按边缘节点缓存公开页面。第一次有人打开时从正式站取回整页。10 秒后，下一位访客先拿到缓存的页面，同时触发后台更新。满 30 秒必须先向正式站核对，失败不会续期或返回过期数据。带 ETag 的正文最多保留 30 分钟供核对，正式站回复 304 才能复用，改版则整页替换。个人页的网址参数只在浏览器里处理，不进入共享缓存。带版本号的静态资源长期复用。版本索引只缓存 5 秒，网页会核对数据版本。

只有 `cloudflare/` 下的代码改了才需要重新部署（`.github/workflows/cloudflare.yml`）。

构建产物里的资源是绝对路径（`/paper-audit-desk/assets/…`），所以镜像会收到两种形态的请求：
镜像根的 `/join`、`/assets/…`，以及带项目前缀的 `/paper-audit-desk/join`、`/paper-audit-desk/assets/…`。
worker 把没带前缀的补上 `/paper-audit-desk`，已经带前缀的原样转发（不会拼成双前缀）；上游跳回 github.io 的
`Location` 也按访客用的形态改回镜像地址。

## 一次性设置（仓库维护者）

1. 注册 Cloudflare（免费）。在 My Profile → API Tokens 新建 token，权限选 Account → Cloudflare Pages → Edit。
2. 在本仓库 Settings → Secrets and variables → Actions 添加：
   - `CLOUDFLARE_API_TOKEN`：上一步的 token
   - `CLOUDFLARE_ACCOUNT_ID`：Cloudflare 控制台右侧栏的 Account ID
3. 在 Actions 页面手动运行一次 `cloudflare` 工作流。它会建好名为 `paper-audit-desk` 的项目并部署，
   地址是 `https://paper-audit-desk.pages.dev/`（名字被占用时，Cloudflare 会给一个带后缀的地址，见运行日志）。

## 本地试跑

```bash
cd cloudflare && npx wrangler@4 pages dev public --port 8788
```
