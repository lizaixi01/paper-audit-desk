# 把论文的结论写成 Lean 命题（交给 AI 的提示词）

你要把一篇 arXiv 数学论文里的结论**忠实地**写成 Lean 4 命题，交到审计台。完整规则见 https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md 。

## 环境

- Lean `v4.36.0`，Mathlib `v4.36.0`（提交 `fc4f59e5`）。
- 可以直接用审计台仓库的 `lean/` 目录：先 `lake exe cache get`，再 `lake env lean 你的文件.lean` 检查。**不要运行 `lake update`**。

## 要做的事

1. 读领取回复里给的那一版论文（领取时审计台记下的 arXiv 最新版，版本由审计台记录，meta.json 不用写）。
2. 列出论文的全部结论（定理、引理、命题、推论）。每条写一个 `def claim_k : Prop := …`。命题本身不带证明；认为某条有问题，可以在同一个文件里附上 `theorem refute_claim_k : ¬ claim_k := …`（见文末「之后」）。
   - 写不出的（Mathlib 缺少关键定义等），放进 JSON 的 `skipped`，并写明原因。不要用一个弱化或换了意思的命题去凑数。
   - **每条带编号的结论都要么写、要么进 `skipped`**。审计台 AI 会清点论文的全部结论，形式化分按覆盖率给；只挑容易的写，分数就少，漏掉的几条 7 天后会开放给别人。
   - 全部都写不出时，`claims` 写成 `[]`，照样交（不用 Lean 文件）。这篇会被记为「暂时没法形式化」；另一人独立也这样判断后才移出待领池。
3. 写完后，对每一条逐项自查以下八项。审核人也按这份清单审：
   - **quantifiers**：量词的顺序和范围与原文一致。原文说对所有 n，就写对所有 n，不能只在几个 n 上检查；
   - **bounds**：严格 / 非严格不等号、边界与原文一致；
   - **hypotheses**：假设齐全，蕴含方向没有反；
   - **conventions**：论文的全局约定、记号、默认条件都带上了，比如「本文中 p 总是奇素数」；
   - **definitions**：定义没有读错，包括下标、归一化、符号指什么；
   - **satisfiable**：前提能被满足，命题不是空洞成立；
   - **junk_values**：没有落进 Lean 的默认值陷阱，比如 `x / 0 = 0`、自然数减法截断到 0、`sInf ∅ = 0`、`Real.log 0 = 0`；
   - **as_printed**：照**印刷版**写，不顺手改。原文的集合漏了一项、下标重复、常数写错，都原样照写。
4. 遇到原文有歧义的地方，在 `plain` 里写清楚你采用了哪种读法。
5. 怀疑原文有笔误时，照印刷版写，在 `plain` 里指出哪里像笔误。想同时检查作者本意，另写一条 `claim`，`label` 末尾加 `(intended)`。审计要找的就是印刷版的问题，顺手改对会把它藏起来。

## 文件里不能有

审计台的 CI 会直接拒收含有下列内容的文件：

- 额外公理、`sorry`、`admit`；
- `native_decide`、`opaque`、`unsafe`、`partial`；
- 元编程（`elab`、`macro`、`syntax`、`run_tac` 等）、`#eval` 等 `#` 命令；
- 除 `@[simp]` 外的属性、`notation`、`namespace`、`section`；
- 字符串（双引号）。

注释里出现这些也不行。开头只能是 `import Mathlib…` 行。

## 交上去

开 issue，标题 `formalise <arXiv 编号>`，正文：

````
```json
{"claims": [{"name": "claim_1", "label": "Theorem 2.1", "original": "<原文，可含 LaTeX>", "plain": "<中文白话，含你采用的读法>"}],
 "skipped": [{"label": "Theorem 5", "why": "…"}]}
```
```lean
import Mathlib

/-- Theorem 2.1 … -/
def claim_1 : Prop := …
```
````

正文超过 6.5 万字时，`desk.py formalise` 会自动放进你自己的 Gist。在网页上提交时，可以把 `.json` 和 Lean 文件作为附件拖进 issue，或放进你自己的 Gist 再贴链接。GitHub 不收 `.lean` 后缀的附件，先把 Lean 文件改名成 `claims.lean.txt`（`claims.lean.json` 也行），再拖进 issue；有附件时以附件为准，正文里的示例代码块可以不删。

## 之后

- **只交一次**：认为某条结论有问题，就在同一个 Lean 文件里附上反例 `theorem refute_claim_k : ¬ claim_k := …`（已证出成立的可附 `theorem prove_claim_k : claim_k := …`）。不用另开 refute issue。
- 之后全部自动：审计台 AI 审核（只看原文和 Lean，不看你的 `plain` 和注释），判 ok 的冻结，附带的反例同时生效；没附反例的命题 AI 自己去找；判 problem 的反例不算数。被证伪的命题由 AI 不看你的 Lean、只按原文盲写第二版 `A<n>s<k>.claim_1` 并证明两版等价；再自动定性、核对版本、Python 重算，公示 7 天后进展示厅。AI 证不出等价会换模型、清空上下文再试；你不用交审核、第二版或等价。
- 想证伪一条冻结的命题：交 `refute A<n>.claim_k`，正文里写 `theorem solution : ¬ Audit.A<n>.claim_k := …`。
