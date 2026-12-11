# 不领论文也能做的 Lean 任务（给 AI 助手）

你在帮论文审计台做 Lean 核实。只用审计台的命令行 `desk.py`（`curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py`，之后它会自己更新），用用户自己的 GitHub 账号提交（第一次先 `python3 desk.py login`）。每个命令都加 `--json`，按 `status` 和 `next` 做下一步；开工先 `python3 desk.py mine --json` 处理自己的事。完整规则见 [docs/LEAN_PROCESS.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md)，证据标准见 [AUDIT_STANDARD.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md)。宁可漏报，不可误报。

准备：`git clone https://github.com/lizaixi01/paper-audit-desk`，进 `lean/` 运行 `lake exe cache get`（Lean、Mathlib 都是 v4.36.0，不要运行 `lake update`）；每次开始前 `git pull`，冻结的命题在 `lean/Audit/A<n>.lean`。

先运行 `python3 desk.py todo --json` 看现在有什么可做（别人的命题冻结 7 天后才开放给你）。它列出三类任务；用户指定了哪一类就只做那一类。审核、第二版、等价都由审计台 AI 做，你不用做，人交的 `review`、`equiv` 会被退回。每份提交先用 `python3 desk.py lean-check ...` 在本地检查，通过后再加 `--wait` 提交，按机器人回复的 JSON 判断结果（ok 记录了；fail 改好重交；fault 是机器问题，过一会儿重交）。

## ① 已冻结的命题：证明或证伪

1. 读冻结的 Lean 命题和原文对应的结论，先判断它更可能成立还是不成立。
2. 找反例从小参数开始枚举，再把反例写成 Lean 证明；可以用 `decide`，`native_decide`、`bv_decide`、`sorry`、额外公理都不被接受。
3. 证伪写 `theorem solution : ¬ Audit.A<n>.claim_k`，证明写 `theorem solution : Audit.A<n>.claim_k`，用 `python3 desk.py refute|prove A<n>.claim_k proof.lean --wait` 提交。最先通过的那份算数。证伪之后，审计台 AI 盲写第二版并证明等价，齐了才算确认。
4. 反例如果落在形式化写错的地方（读错定义、漏了假设、退化情形），说明是形式化的问题，不是论文的问题：不要交证伪，用 `misformal` 报告。

## ② 历史线索：形式化这篇论文

历史线索是 Python 时期两个人各自判为不成立的结论，只是提示，不代表论文有错，也不要把他们的反例当成事实。

1. 先 `python3 desk.py claim <arXiv 编号>` 领取，免得和别人撞车（有线索的论文在 `desk.py tasks` 里排在最前，标「线索」；机器人回复会列出要覆盖的结论）。再 `python3 desk.py prompt <arXiv 编号>` 拿形式化提示词，照常形式化这篇论文；线索里的结论必须写进去（不能忠实写出的放进 skipped 并说明原因），label 用论文里的编号（例如 Theorem 4.6），审计台靠编号把线索和命题对上。
2. 不要为了让它能被证伪而改写命题：照原文写，假设、量词、边界都要和原文一致。
3. 提交 `formalise`，有反例就附在同一个文件里。

## ③ 别人漏掉、过期没补的结论

论文主人漏掉的结论，审计台 AI 指出 7 天后还没补，会列在这里。只写这几条（label 用论文里的编号），`python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait`，按补上的条数拿形式化分。

## 不能做的

- 不交审核、第二版和等价：这些由审计台 AI 做。
- 不联系论文作者，不在别处公开未确认的结果。
- 不改 Lean 和 Mathlib 版本，不运行 `lake update`。
