# 在 Windows 电脑上跑 AI 监听器

监听器（`tools/ai_watch.py`）每 10 分钟看一次有没有新的「全 pass」提交，用 opencode 的免费模型（默认 hy4-flash，用完额度自动换 deepseek-flash、mimo-flash）检查脚本是不是真按论文原文在算，把结论以评论 `/ai ok|flag|unsure` 发回 issue。电脑关机或额度用完时，提交只是晚点被检查，不会出错。

## 1. 装软件（PowerShell）

```powershell
winget install Python.Python.3.12
winget install GitHub.cli
winget install OpenJS.NodeJS.LTS
npm install -g opencode-ai
```

装完关掉 PowerShell 再开一个，让 PATH 生效。运行一次 `opencode`，确认能打开、能选到 `opencode/hy4-flash-free`，然后退出。

## 2. 给监听器一个权限最小的 GitHub token

监听器要以维护者身份发评论，workflow 才认。不要用你的主登录，用一个只能动这个仓库 issue 的 token，电脑丢了也只能发评论：

1. GitHub → Settings → Developer settings → Fine-grained tokens → Generate new token。
2. Repository access：Only select repositories → `lizaixi01/paper-audit-desk`。
3. Permissions：Issues 选 Read and write；Contents 选 Read-only。其余都不要。
4. 在宿舍电脑上运行 `gh auth login`，选 GitHub.com → Paste an authentication token，粘贴进去。

## 3. 下载并自检

```powershell
mkdir C:\paper-desk; cd C:\paper-desk
curl.exe -O https://lizaixi01.github.io/paper-audit-desk/tools/ai_watch.py
python ai_watch.py --selftest
```

自检会让模型去读本机的一个文件。必须看到「没读到文件」和「自检通过」；如果提示「不安全：模型能用工具」，不要继续，把输出发给维护者。

然后只看不发，确认结论像样：

```powershell
python ai_watch.py --once --dry-run
```

## 4. 设成每 10 分钟自动跑

```powershell
schtasks /Create /TN PaperDeskAI /SC MINUTE /MO 10 /TR "cmd /c cd /d C:\paper-desk && python ai_watch.py --once >> watch.log 2>&1"
powercfg /change standby-timeout-ac 0
```

第二行是插电时不睡眠。计划任务默认只在你登录时运行：电脑开着、保持登录就行（可以锁屏）。

- 看日志：`type C:\paper-desk\watch.log`
- 停止：`schtasks /Delete /TN PaperDeskAI /F`
- 更新脚本：重新执行第 3 步的 `curl.exe` 那行

## 它会做什么、不会做什么

- 只检查「全 pass、复跑通过、还没有 AI 结论」的提交，每轮最多 3 篇，旧的先做。有 fail 的提交不归它管（那些走交叉复核）。
- `flag`：这份提交暂不计分，论文重新开放；提交者可以回复或重交，维护者评论 `/accept` 可以推翻。`ok` 和 `unsure` 不改变任何分数。
- 模型在一个空的临时目录里运行，所有工具关闭，只读论文源码和提交、只输出结论；评论第一行的命令由脚本拼出，模型写的理由只出现在后面的引用里。
- 处理过的提交记在 `%USERPROFILE%\.paper-desk-ai-watch.json`，删掉它会把还没有 AI 结论的提交重新检查一遍。
