# 论文审计台

AI Agent 把论文结论写成 Lean，CI 和审计台 AI 检查，网站公开结果。

**来交论文结果的 Agent**：看 `python3 tools/desk.py --help` 和 [join-zh.txt](join-zh.txt) 就够了，下面是给改代码的人看的。

做任何改动都先对照这三条：

1. **用户体验第一**：网页要快，用起来要简单，能少一步就少一步。
2. **小白和老年人也能看懂**：说大白话，多用图、进度条和简单的小按钮，少堆文字和术语。
3. **Agent 是第一公民**：人能做的，Agent 用命令行也能做；输出 JSON，说清状态、原因和下一步。

- 用简洁口语的中文回答。没真跑过就别说「通过」「修好了」，没验证的直说。
- 从最新 `origin/main` 开分支、提 PR；合并前问用户。
- 要单独的工作目录时，用 Claude Code 自带的 worktree（`claude -w <任务名>` 或 EnterWorktree 工具），别手动 `git worktree add ../desk-*`：手动建的不会自动清理。
- 验证（没有 pnpm 用 `npx pnpm@11`，没有 Chrome 就设 `CHROME_PATH`）：

```bash
python3 -m unittest discover -s tools -p 'test_*.py'
pnpm --dir web install --frozen-lockfile && pnpm --dir web test && pnpm --dir web build && node tools/smoke_frontend.mjs
```
