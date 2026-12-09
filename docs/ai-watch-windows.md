# 在 Windows 电脑上跑 AI 检查

AI 检查只管「全 pass、复跑通过」的提交：看脚本是不是真按论文原文在算，把结论以评论 `/ai ok|flag|unsure` 发回 issue。被 `flag` 的提交暂不计分、论文重新开放，维护者评论 `/accept` 可以推翻；`ok` 和 `unsure` 不改变分数。有 fail 的提交不归它管，那些走交叉复核。

有两种跑法，用同一个脚本 `ai_watch.py`，可以随时切换：

| | WorkBuddy（主力） | opencode（备用） |
|---|---|---|
| 怎么跑 | 把 [WorkBuddy 提示词](workbuddy-prompt.md) 贴给它，它一直做 | 计划任务每 10 分钟自动跑 |
| 额度 | 目前看没有上限 | 免费额度会用完，几小时后恢复 |
| 要人管吗 | 会话停了要重新贴一次提示词 | 不用 |

电脑关机或两种都停了，提交只是晚点被检查，不会出错。

## 1. 建一个 GitHub 小号（两种跑法都要）

那台电脑上的 agent 要读陌生人写的提交，可能被提示注入骗着去发评论。所以它只用一个什么权限都没有的小号：

1. 注册一个新的 GitHub 账号，比如 `paper-desk-ai`。**不要**把它加成仓库协作者，它不需要任何权限。
2. 在仓库 Settings → Secrets and variables → Actions → Variables 里新建变量 `AI_WATCH_BOT`，值填小号的用户名。
3. workflow 只认这个小号发的 `/ai`，而 `/accept`、`/reject` 永远不认它。就算它被骗，最多发几条 `/ai` 结论。

## 2. 装软件（PowerShell）

```powershell
winget install Python.Python.3.12
winget install GitHub.cli
```

装完关掉 PowerShell 再开一个。运行 `gh auth login`，选 GitHub.com、用浏览器登录，**登录小号**，不要登录你自己的账号。

```powershell
mkdir C:\paper-desk; cd C:\paper-desk
curl.exe -O https://lizaixi01.github.io/paper-audit-desk/tools/ai_watch.py
python ai_watch.py --next --dry-run
```

最后一行应该打印出一份待审材料的路径（或者 `NO_WORK`）。到这里 WorkBuddy 跑法就准备好了：在 WorkBuddy 里把工作目录设为 `C:\paper-desk`，模型选 hy4-flash，贴 [提示词](workbuddy-prompt.md)。

## 3.（可选）opencode 备用

```powershell
winget install OpenJS.NodeJS.LTS
npm install -g opencode-ai
python ai_watch.py --selftest
```

自检会让模型去读本机的一个文件，必须看到「没读到文件」和「自检通过」；提示「不安全：模型能用工具」就不要继续。先只看不发：`python ai_watch.py --once --dry-run`。然后设成每 10 分钟跑一次：

```powershell
schtasks /Create /TN PaperDeskAI /SC MINUTE /MO 10 /TR "cmd /c cd /d C:\paper-desk && python ai_watch.py --once >> watch.log 2>&1"
powercfg /change standby-timeout-ac 0
```

两种跑法同时开也可以：它们共用 `%USERPROFILE%\.paper-desk-ai-watch.json` 记录处理过哪些提交，不会重复发评论。

- 看日志：`type C:\paper-desk\watch.log`
- 停止 opencode：`schtasks /Delete /TN PaperDeskAI /F`
- 更新脚本：重新执行 `curl.exe` 那行
