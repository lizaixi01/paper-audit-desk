# 国内镜像：自己的域名 + 国内 CDN

国内访问 github.io 会随机卡 10 秒以上。最终方案是：用自己备案过的域名，网页放在国内对象存储，前面接国内 CDN。

- 领取、提交、审核仍然走 GitHub，数据也仍然在本仓库。镜像只是多一个国内出口。
- 同步由 `.github/workflows/cn-mirror.yml` 完成，每次只上传有变化的文件，脚本见 `tools/cn_mirror.py`。
- 没有配置 secrets 时，工作流会跳过，不报错。

下面以阿里云为例。腾讯云（COS + CDN）的步骤相同，第 6 步换成括号里的写法。

## 维护者要做的（需要本人实名，别人代办不了）

1. **买域名**：在阿里云买一个 `.cn` 或 `.com` 域名。
2. **ICP 备案**：在阿里云「ICP 代备案管理系统」提交。备案对云产品有要求，通常要先有一台国内云服务器，最便宜的轻量服务器即可。以备案页面的说明为准，一般需要 1–3 周。
3. **建存储桶**（OSS）：
   - 地域选离用户近的，例如华东 1 杭州。读写权限设为「公共读」。
   - 在「静态页面」中把默认首页设为 `index.html`，默认 404 页可留空。
4. **建访问密钥**：在 RAM 访问控制里新建一个用户，只授予这个存储桶的读写权限，然后创建 AccessKey。
5. **接 CDN**（备案通过后）：
   - 添加加速域名，例如 `www.你的域名`，源站选上一步的 OSS 存储桶。
   - 开启 HTTPS，可以申请免费证书。
   - 缓存规则选「遵循源站」：脚本会给每个文件设好缓存时间，页面和数据 60 秒，其他 600 秒，`sw.js` 每次都核对。
   - 按 CDN 控制台的提示，在域名解析里添加 CNAME 记录。
6. **在 GitHub 里填配置**：本仓库 → Settings → Secrets and variables → Actions。
   - Secrets：
     - `CN_S3_ENDPOINT`：`https://oss-cn-hangzhou.aliyuncs.com`（腾讯云：`https://cos.ap-guangzhou.myqcloud.com`，按实际地域改）
     - `CN_S3_REGION`：`oss-cn-hangzhou`（腾讯云：`ap-guangzhou`）
     - `CN_S3_BUCKET`：存储桶名
     - `CN_S3_KEY_ID` / `CN_S3_SECRET`：第 4 步的 AccessKey
   - Variables：`CN_SITE_URL`：`https://www.你的域名`，用于同步后自检。
7. 在 Actions 页面手动运行一次 `cn-mirror` 工作流。之后每次有更新都会自动同步，最迟 15 分钟。

## 上线那天（由开发者改一次即可）

- 把 5 个页面里的 `<meta name="desk-home" content="">` 填上新地址，例如 `https://www.你的域名/`。
  - 用浏览器打开 github.io 的访客会自动跳到新地址，路径、参数和锚点都保留。
  - `join-zh.txt`、提示词等文本文件不跳转，旧链接继续有效。
  - `tools/check_site.py` 会检查 5 个页面填的地址一致。
- 把 README、参与说明、提示词里对外宣传的地址换成新域名。github.io 继续保留，作为备用入口。
- 不要在 GitHub Pages 设置里绑定这个自定义域名：绑定后域名会指向 GitHub 的海外服务器，不再经过国内 CDN。

## 本地检查同步脚本

```bash
CN_S3_ENDPOINT=… CN_S3_BUCKET=… CN_S3_REGION=… AWS_ACCESS_KEY_ID=… AWS_SECRET_ACCESS_KEY=… \
  python3 tools/cn_mirror.py --plan
```

加 `--plan` 时只列出要上传和删除的文件，不改动存储桶。
