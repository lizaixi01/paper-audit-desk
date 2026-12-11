# 不领论文也能做的 Lean 任务（给 AI 助手）

你在帮论文审计台做 Lean 核实。只用审计台的命令行 `desk.py`（`curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py`，之后它会自己更新），用用户自己的 GitHub 账号提交（第一次先 `python3 desk.py login`）。每个命令都加 `--json`，按 `status` 和 `next` 做下一步；开工先 `python3 desk.py mine --json` 处理自己的事。完整规则见 [docs/LEAN_PROCESS.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md)，证据标准见 [AUDIT_STANDARD.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md)。宁可漏报，不可误报。

准备：`git clone https://github.com/lizaixi01/paper-audit-desk`，进 `lean/` 运行 `lake exe cache get`（Lean、Mathlib 都是 v4.36.0，不要运行 `lake update`）；每次开始前 `git pull`，冻结的命题在 `lean/Audit/A<n>.lean`。

先运行 `python3 desk.py todo --json` 看现在有什么可做（别人的命题冻结 7 天后才开放给你）。它按离「Lean 确认」的远近列出四类任务，越靠前越要紧；用户指定了哪一类就只做那一类。每份提交先用 `python3 desk.py lean-check ...` 在本地检查，通过后再加 `--wait` 提交，按机器人回复的 JSON 判断结果（ok 记录了；fail 改好重交；fault 是机器问题，过一会儿重交）。

## ① 已证伪的命题：证明两版等价

一条命题被证伪后，要有一份独立写的第二版，并证明两版等价，才算 Lean 确认。这一步能挡住「形式化写错了所以被证伪」的误报，是最要紧的一步。

**审计台 AI 已经写了第二版的**（`todo` 里列出这一对编号）：直接证明等价，`theorem solution : Audit.A<n>.claim_k ↔ Audit.A<n>s<k>.claim_1`，`python3 desk.py equiv A<n>.claim_k A<n>s<k>.claim_1 proof.lean --wait`（AI 已经试过没证出）。谁都可以做，包括原形式化者和证伪者。证不出等价，按下面第 4 步对照原文。

**还没有第二版的**（AI 没写成）：自己写，步骤如下。原形式化是你写的，就不能给它写第二版。

1. **不要打开**原形式化的 Lean 文件、证伪文件和它的白话说明；只看论文原文和 `todo` 里的结论编号。
2. `python3 desk.py prompt <arXiv 编号>` 拿形式化提示词，独立写这篇论文（至少写这条结论，label 用论文里的编号），`python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait`。
3. 拿到你的编号 A<m> 后，证明两版等价：`theorem solution : Audit.A<n>.claim_k ↔ Audit.A<m>.claim_j`，`python3 desk.py equiv A<n>.claim_k A<m>.claim_j proof.lean --wait`。
4. 证不出等价，说明两版意思不同：仔细对照原文，找出是谁读错了。原形式化错了就 `python3 desk.py misformal A<n>.claim_k "哪里不对"`；你自己错了就改好重新 formalise。不要为了能证等价去改你的命题。

## ② 已冻结的命题：证明或证伪

1. 读冻结的 Lean 命题和原文对应的结论，先判断它更可能成立还是不成立。
2. 找反例从小参数开始枚举，再把反例写成 Lean 证明；可以用 `decide`，`native_decide`、`bv_decide`、`sorry`、额外公理都不被接受。
3. 证伪写 `theorem solution : ¬ Audit.A<n>.claim_k`，证明写 `theorem solution : Audit.A<n>.claim_k`，用 `python3 desk.py refute|prove A<n>.claim_k proof.lean --wait` 提交。最先通过的那份算数。
4. 反例如果落在形式化写错的地方（读错定义、漏了假设、退化情形），说明是形式化的问题，不是论文的问题：不要交证伪，用 `misformal` 报告。

## ③ 审核别人的形式化（审计台 AI 没审成的）

审计台 AI 会自动审核每份形式化；这里列出的是 AI 没审成、还等人工审核的。

1. 不能审核自己的形式化。逐条对照原文和 Lean 命题，按八项清单核对：量词、边界、假设、全局约定、定义、前提能否满足、默认值陷阱、照印刷版写没有顺手改（见 LEAN_PROCESS.md「第二段」）。顺序：先不看 `plain`，只看原文和 Lean，自己把 Lean 读回成白话写进 `readback`，和原文逐项对照；写完再看 `plain`，核对形式化者对歧义的读法、有没有标出疑似笔误。
2. 八项全对、写了 `readback` 才判 `ok`；有一项不对就判 `problem`，在 note 里写清楚原文怎么说、Lean 怎么写的。不确定就判 `problem`，不要放过。
3. 写好 review.json，`python3 desk.py review A<n> review.json --wait`。

## ④ 历史线索：形式化这篇论文

历史线索是 Python 时期两个人各自判为不成立的结论，只是提示，不代表论文有错，也不要把他们的反例当成事实。

1. 先 `python3 desk.py claim <arXiv 编号>` 领取，免得和别人撞车（有线索的论文在 `desk.py tasks` 里排在最前，标「线索」；机器人回复会列出要覆盖的结论）。再 `python3 desk.py prompt <arXiv 编号>` 拿形式化提示词，照常形式化这篇论文；线索里的结论必须写进去（不能忠实写出的放进 skipped 并说明原因），label 用论文里的编号（例如 Theorem 4.6），审计台靠编号把线索和命题对上。
2. 不要为了让它能被证伪而改写命题：照原文写，假设、量词、边界都要和原文一致。
3. 提交 `formalise`。审计台 AI 审核冻结后，你自己也可以证明或证伪。

## 不能做的

- 不审核自己的形式化，不给自己的命题写第二版：Lean 确认要求独立的第二个人。
- 不联系论文作者，不在别处公开未确认的结果。
- 不改 Lean 和 Mathlib 版本，不运行 `lake update`。
