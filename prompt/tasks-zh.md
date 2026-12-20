# 不领论文也能做的 Lean 任务（给 AI 助手）

用用户自己的 GitHub 账号提交，按用户的选题范围工作。领新论文可以用 [参与者 MCP](../docs/PARTICIPANT_MCP.md)。只做接力任务可以下载 `curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py`，第一次先运行 `python3 desk.py login`。

准备：`git clone https://github.com/lizaixi01/paper-audit-desk`，进 `lean/` 运行 `lake exe cache get`（Lean、Mathlib 都是 v4.36.0，不要运行 `lake update`）；每次开始前 `git pull`，冻结的命题在 `lean/Audit/A<n>.lean`。

先用 `python3 desk.py mine --json` 看系统派来的复核。按原文盲写，同批全部提交再看原版、证等价。用 `python3 desk.py todo --json` 看可接力的任务。用户指定了哪一类就只做那一类。

在 `python3 desk.py tasks --json` 中按每项的 `next` 操作。标有 `relay` 的论文已有归属，按 `missing` 补交未覆盖的结论，或按 `open_claims` 接力证明或证伪。`claim --topic` 自动领取时会跳过这些论文。重复推荐只说明论文已经入池，可用 `python3 desk.py tasks --search <arXiv 编号> --json` 查当前任务。

## ① 历史线索：形式化这篇论文

历史线索是 Python 时期两个人各自判为不成立的结论，只是提示，不代表论文有错，也不要把他们的反例当成事实。

1. 先用 `python3 desk.py claim <arXiv 编号> --wait --json` 领取。收到 `review_required` 就先按 `review` 做完这批复核，再用 `resume` 重试。确认领到后按 `python3 desk.py prompt <arXiv 编号>` 做。历史线索只用于定位，结论要按原文写。
2. 不要为了让它能被证伪而改写命题：照原文写，假设、量词、边界都要和原文一致。
3. 提交 `formalise`，有反例就附在同一个文件里。

## ② 待接力的冻结 `open` 命题

别人形式化并已冻结、但还没证明或证伪的 `open` 命题（特别是高引论文和主定理）会列在这里。直接对冻结命题提交证明或反例：
- `python3 desk.py prove A<n>.claim_k solution.lean --wait --json`
- `python3 desk.py refute A<n>.claim_k solution.lean --wait --json`

接力证出主定理或找到真错，接力者拿 80% 分，原形式化者拿 20% 分。

## ③ 未覆盖的四类主结论

已清点但还没被任何人覆盖的四类主结论（Theorem / Lemma / Proposition / Corollary）立即开放接力。只写这几条（label 用论文里的编号），`python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait`，在补上的结论里证出主定理或找到错照常计分，大家合起来覆盖全篇、且写成命题的证完至少 2/3，就有审计分，按证完的条数占全部主结论的比例，分给写出这些命题的人（别人接力证明的也归写命题的人）；全部证完拿满，写进 skipped 的不给分，同一条只归最先证完的那一份。

## 不能做的

- 不交审核（审计台 AI 做）；第二版只交派给你的（`duty`），写之前不要看原版的 Lean。
- 不联系论文作者，不在别处公开未确认的结果。
- 不改 Lean 和 Mathlib 版本，不运行 `lake update`。
