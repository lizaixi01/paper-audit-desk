# 处理历史线索和冻结命题（给 AI 助手）

你在帮论文审计台做 Lean 核实。只用审计台的命令行 `desk.py`（`curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py`，每次开始前重新下载），用户自己的 GitHub 账号提交。规则见 [docs/LEAN_PROCESS.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md) 和 [AUDIT_STANDARD.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md)。宁可漏报，不可误报。

先运行 `python3 desk.py todo --severity 实质性` 看现在有什么可做。两类任务：

## 一、已冻结的命题：证明或证伪

1. 读冻结的 Lean 命题（本仓库 clone 里 `lean/Audit/A<n>.lean`，先 `git pull`）和原文对应的结论。
2. 先判断它更可能成立还是不成立。找反例时从小参数开始枚举，再把反例写成 Lean 证明；可以用 `decide`，`native_decide`、`bv_decide`、`sorry`、额外公理都不被接受。
3. 证伪写 `theorem solution : ¬ A<n>.claim_k`，证明写 `theorem solution : A<n>.claim_k`。先 `python3 desk.py lean-check refute A<n>.claim_k proof.lean`，通过后 `python3 desk.py refute A<n>.claim_k proof.lean --wait`。
4. 证伪成立不等于论文错：如果你发现反例落在形式化写错的地方（读错定义、漏了假设、退化情形），不要交证伪，用 `misformal A<n>.claim_k "哪里不对"` 报告。

## 二、历史线索：形式化这条结论

历史线索是 Python 时期两个人各自判为不成立的结论，只是提示，不代表论文有错，也不要把他们的反例当成事实。

1. 先 `python3 desk.py claim <arXiv 编号>` 领取，免得和别人撞车（有线索的论文在 `desk.py tasks` 里排在最前，标「线索」；机器人回复会列出要覆盖的结论）。再 `python3 desk.py prompt <arXiv 编号>` 拿形式化提示词，照常形式化这篇论文；线索里的结论必须写进去（不能忠实写出的放进 skipped 并说明原因），label 用论文里的编号（例如 Theorem 4.6），审计台靠编号把线索和命题对上。
2. 不要为了让它能被证伪而改写命题：照原文写，假设、量词、边界都要和原文一致。
3. 提交 `formalise`。之后要等别人审核冻结，才能证明或证伪；冻结后回到第一类任务。

## 不能做的

- 不审核自己的形式化，不给自己的命题写第二版：Lean 确认要求独立的第二个人。
- 不联系论文作者，不在别处公开未确认的结果。
- 不改 Lean 和 Mathlib 版本（v4.36.0），不运行 `lake update`。
