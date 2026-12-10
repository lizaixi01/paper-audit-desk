# 判断论文能不能用 Lean 审计（给侦察 Agent）

你的任务：逐篇读 `todo.jsonl` 里的论文，判断它的主要结论能不能**忠实地**写成 Lean 4 + Mathlib 的命题。你只做判断，不写 Lean，不写证明，不改审计台的任何文件。

## 输入

`todo.jsonl` 由 `python3 tools/add_screened.py todo` 生成。每行一篇：`arxiv`、`title`、`primary`（arXiv 主分类）、`abstract`。按顺序做，做多少交多少。

## 输出

写一个 `judgements.jsonl`，**每篇一行 JSON**，不要别的文字：

```json
{"arxiv": "1807.06376", "formalisable": true, "mathlib": ["SimpleGraph", "SimpleGraph.cycleGraph", "SimpleGraph.CliqueFree"], "claim": "对 n ≥ 4，圈与完全图的 Ramsey 数 r(C_n, K_4) 的精确值", "why": "只用到图、圈、团，Mathlib 都有"}
{"arxiv": "1705.00770", "formalisable": false, "mathlib": [], "claim": "", "why": "核心对象 LCD 码（线性互补对偶码）在 Mathlib 里没有，要先自己定义线性码的对偶和 hull"}
```

- `formalisable`：`true` 或 `false`。
- `mathlib`：写命题要用到的 **Mathlib 里真实存在的完整名字**（如 `Nat.Prime`、`ZMod`、`Finset.card`、`SimpleGraph.chromaticNumber`）。`true` 时至少写 1 个、最多 20 个。
- `claim`：一句话说要形式化的主要结论（中文）。
- `why`：一句话说理由；`false` 时写清缺什么。

## 判断标准（拿不准就写 false）

写 `true` 必须同时满足：

1. 主要结论里的核心对象，Mathlib 已经有定义，或者只要几行辅助定义就能忠实写出（比如“图的某个参数等于什么”）。
2. 结论是确定的数学命题：等式、不等式、存在性、分类、精确值、界。
3. 不依赖 Mathlib 没有的大块理论，比如概形与上同调、模形式、Sobolev 空间、随机过程、量子群、具体的密码协议。

以下情况写 `false`：

- 核心概念 Mathlib 没有，要先自己搭一套理论（例如 LCD 码、Coxeter 弱序、图能量、各种专门的码或序列族）；
- 结论主要是算法、复杂度类、实验或数值结果；
- 摘要看不出具体结论是什么。

## 会被机器核对

- `mathlib` 里的每个名字都会在本地 Mathlib 源码里查一遍。**只要有一个查不到，这篇就算不合格**。不确定的名字不要写，编造的名字一查就会露馅。
- 编号不在 `todo.jsonl` 里、字段不全、不是合法 JSON 的行，会被直接丢掉。
- 放进待领池后，有人会真的去形式化。判成 `true` 却写不出来的论文，最后会被两个人标记为“暂时没法形式化”并移出待领池。所以宁可少判 `true`。

## 交付

把 `judgements.jsonl` 交给维护者。维护者运行：

```
python3 tools/add_screened.py add screened.jsonl judgements.jsonl --pr
```

这条命令会核对格式和 Mathlib 名字，把通过的论文（一次最多 500 篇）放进待领池，并开一个 PR。
