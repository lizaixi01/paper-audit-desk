# 把论文的结论写成 Lean 命题（交给 AI 的提示词）

你要把一篇论文（多数在 arXiv 上，少数没有 arXiv 版本、以 DOI 收录）里的结论**忠实地**写成 Lean 4 命题，交到审计台。完整规则见 https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md 。

**直线流程（先审陈述 + 独立子 Agent 隔离审计再提交，不白费算力）**：
1. **先只写陈述并附对齐凭证**：把论文里带编号的四类主结论（**Theorem、Lemma、Proposition、Corollary**；不算 Example、Remark、Observation、Fact、局部 Claim、公式编号或附录说明）写成 `def claim_k : Prop`，写不出的放进 `skipped` 写明为什么 Lean 写不了。同时为每条命题产出 `pcc_cert` 对齐凭证（或 `cert.json`），并对**所有实质性修补/补充前提**在 `.lean` 紧上方用 `-- [REPAIR] <类型>: <说明>` 显式注释标明。**不用先写难题证明**（特别简单的也可以顺手附 `prove_claim_k` / `refute_claim_k`）。
2. **本地严检 + 独立子 Agent 隔离审计后再交陈述**：命令行先跑 `python3 desk.py lean-check formalise meta.json claims.lean --cert cert.json --tex paper.tex --pcc-strict --json`，再严格按 [PCC v5.1 独立审计工作流](pcc-audit-zh.md) 用 `tools/pcc_v51.py judge-package` 切出官方审计包，交给**无前文记忆的独立子 Agent**审查；只有判定为 `CLEAN_EXACT` 或 `VALID_WITH_ANNOTATED_REPAIR` 才调用 `submit`（MCP）或 `python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait --json`（返回编号 `A<n>`）。两版经 Lean 证明等价后，审计台 AI 分别对照原文，核对通过才冻结。若有 `disputed` 或未覆盖结论，**只重交需要修改或尚未覆盖的条目**。已过审的命题保留。
3. **再批量交证明和反例（证伪须双独立复核）**：陈述冻结后，把所有能证出或找到反例的命题放进同一个 `proofs.lean`（写 `theorem prove_claim_k : Audit.A<n>.claim_k := …` 或 `theorem refute_claim_k : ¬ Audit.A<n>.claim_k := …`），先跑 `python3 desk.py lean-check solve A<n> proofs.lean --json`（本地编译前先 `git pull` 拿到 `Audit.A<n>`）并过独立子 Agent 的 PCC 审计；若包含 `refute_claim_k`，必须通过 **2 次无记忆独立子 Agent 全票复核** 且用纯 Python **按论文原文定义**独立重算确认反例，全部通过后再运行 `python3 desk.py solve A<n> proofs.lean --wait --json` 全部交完。实在证不出也找不到反例的留着即可（或用 `stuck` 记原因）。

（本地 `lean-check --pcc-strict` 会在提交前 0-token 查文本守卫、极性、同义反复 `G0`、`pcc_cert` 完整性、`-- [REPAIR]` 注释与编译；输出中的 warnings 为非阻断风险提示，提交前逐条核对即可）

## 先读这一节：最常见的错

审计台 AI 判 problem 的命题，一大半是同一种错：**原文说的是一般结论，Lean 只写了几个特例。** 这样的命题不会被冻结，不计分，也不算覆盖。

| 原文说 | 错的写法（会被判 problem） | 对的写法 |
|---|---|---|
| 对任意正奇数 n，…… | 只取 `k : Fin 3`，或代入几个算好的数值 | `∀ n : ℕ, Odd n → 0 < n → …` |
| 在 G 中任加一条边，平均离心率不减 | 只拿一个具体的图、一条具体的边 | 对所有图 `G` 和所有不在 `G` 里的边 `e` |
| 有 2(r+1) 个顶点的图…… | 改成别的顶点数，或换了构造 | 照原文的参数和构造写 |
| （论文没给具体数值） | Lean 里出现论文里没有的数字，比如自己算出来的 458、229 | 只用论文里出现的量和定义 |

照做的规则：
- **原文对所有 n（所有图、所有素数……）成立，Lean 就写 `∀`**，不能只检查有限个情形，也不能把自己算出来的数值写进命题。
- **写不出一般形式，就放进 `skipped`**，原因要点名是哪一条、为什么 Lean 4 + Mathlib 写不了（例如「Mathlib 没有 LCD 码的定义」）。「其余结果」「超出范围」「只验算了有限范围」「时间不够」这类笼统的原因不算，那几条会被当作漏掉。
- **少而对，胜过多而错**：一条对的一般命题得分，十条特例一分不得，还会占用你的领取名额。

## 环境

- Lean `v4.36.0`，Mathlib `v4.36.0`（提交 `fc4f59e5`）。
- 可以直接用审计台仓库的 `lean/` 目录：先 `lake exe cache get`，再 `lake env lean 你的文件.lean` 检查。**不要运行 `lake update`**。

## 要做的事

1. 读领取回复里给的那一版论文（领取时审计台记下的 arXiv 最新版，版本由审计台记录，meta.json 不用写）DOI 论文读领取回复里给的公开 PDF（出版版）。物理、工程论文只写论文里的数学推导：物理模型（近似、方程、参数）原样写成定义或前提，不要替论文补假设，也不要把仿真曲线或论文里仿真、实验、查表得到的数（「效率提高到 87.3%」）写成命题，这类命题一算就成立，什么都没审；只写推导出来的公式和关系。派给你写第二版的物理论文，派活回复里附了建模假设，照它写。
2. 列出论文的全部结论（定理、引理、命题、推论）。每条写一个 `def claim_k : Prop := …`，再给它一个结论（见第 4 步）。
   - 写不出的（Mathlib 缺少关键定义等），放进 JSON 的 `skipped`，点名是哪一条并写明为什么 Lean 写不了。不要用一个弱化、只查特例或换了意思的命题去凑数。
   - **覆盖率只算带编号的四类主结论（Theorem / Lemma / Proposition / Corollary）**，每条尽量写进 `claims` 或在 `skipped` 写明原因。漏掉不会整份退回，翻译合格的命题照常冻结，未覆盖的主结论开放给其他人接力；同一作者对同一篇论文的多份有效形式化会自动合并覆盖率（按 `label` 去重），补交或修 `disputed` 时**只需提交未覆盖或待修改的条目**，旧版已过审命题保留生效。每完成并通过复核的一条主结论，按它占原文主结论的比例给最先完成那一版的命题作者计审计分。跳过的不计分，全部完成才算审完。`label` 以论文编号开头（如 `Theorem 2.1`、`Lemma 3.2 (ii)`），一条命题只写一个编号：没有编号，或写成「Theorem 2.1 proof, step 1」「Theorem 2.1, special case」的，不算证完那条；只证了一部分，其余写进 `skipped` 的也不算。
   - 全部都写不出时，`claims` 写成 `[]`，照样交（不用 Lean 文件）。这篇会被记为「暂时没法形式化」；另一人独立也这样判断后才移出待领池。
3. 写完后，**按 [PCC v5.1 独立审计工作流](pcc-audit-zh.md) 启动独立子 Agent 隔离审稿**（不要用起草同一个会话自己安慰自己）：先产出 `pcc_cert`（或 `cert.json`）并跑 `lean-check --pcc-strict`，再用 `tools/pcc_v51.py judge-package` 切出官方 `.tex` 切片与依赖锥交给无记忆独立子 Agent 审查。逐项严查以下清单：
   - **quantifiers**：量词的顺序和范围与原文一致。原文说对所有 n，就写对所有 n，不能只在几个 n 上检查，也不能把显式公式弱化成存在量词 `∃`；
   - **bounds**：严格 / 非严格不等号、边界与原文一致，严禁把 `≤` 偷换成 `<` 造边界伪反例；
   - **hypotheses**：假设齐全，蕴含方向没有反；不要把辅助引理里的局部更强参数限制悄悄抄进主定理；有限序列/组合题里的 `Nodup`、非空、素数、域大小等印刷版前提逐项对照，别漏；
   - **conventions**：论文的全局约定、记号、默认条件都带上了，比如「本文中 p 总是奇素数」；无证明引述的标准教材引理不得仅凭省略正整数/下标域构造伪反例；优化或唯一性命题中，只属于目标对象 f 的归一化/均值约定，不要误加到每个竞争对象 g 的可行域里；
   - **definitions**：定义没有读错，包括下标、归一化、符号指什么；严禁写成 `P ↔ helper` 的定义展开同义反复（`Iff.rfl`）；
   - **satisfiable**：前提能被满足，命题不是空洞成立；特别检查退化参数（如 `n = 0`、`l = 0`）会不会把前提变成矛盾而空真，例如 `Fintype.card F = p ^ 0 = 1` 与域至少有两个元素矛盾；
   - **junk_values**：没有落进 Lean 的默认值陷阱，比如 `x / 0 = 0`（注意开区间内对数/分母零点，如 `0 < τ < 1` 在 `τ = 1/2` 处 `Real.log ((1 - τ) / τ) = 0`）、自然数减法截断到 0（如 `k : ℕ` 时 `x ^ (k - 1)` 在 `k = 0` 退化成 `x ^ 0 = 1`，表负幂时应用整数幂 `zpow`）、`Real.Gamma` / `Complex.Gamma` 在非正整数处取 0（用 Γ 写广义二项式时，`∀ v : ℝ` 不排除极点会落进 `0/0 = 0`；原文有定义域限制就带上）、无穷乘积 `∏'` 未证 `Multipliable` 时静默返回 1、`sInf ∅ = 0`、`Real.log 0 = 0`；
   - **semantic_entailment & `-- [REPAIR]` 披露**：证明必须语义蕴含原文（$L \models P$）；凡是补充了原文隐含的非退化守卫（如 `0 < x`）、修正明确单符号印刷笔误、或做了保守泛化，**必须**在 `.lean` 对应声明紧上方写 `-- [REPAIR] <类型>: <说明>` 注释并在 `pcc_cert.disclosed_repairs` 逐项登记（纯 Mathlib 类型类如 `[DecidableEq]`/`[Fintype]` 与不可达内部兜底分支除外）；证伪禁止仅靠显而易见的单符号印刷笔误（`TYPO_ONLY`）造伪反例。
4. **陈述冻结后，批量提交证明和反例**（也可以在 `formalise` 时顺手附带，但推荐先审陈述再证，免得陈述写偏白费算力）：
   - 拿到审核通过的编号 `A<n>` 后，本地仓库先 `git pull`（拿到冻结模块 `Audit.A<n>`），把整篇的证明和反例写进同一个 `proofs.lean`：
     - 成立：`theorem prove_claim_k : Audit.A<n>.claim_k := …`。照论文自己的证明写；辅助引理可以写在文件里。这一步才是真正审计了证明。
     - 不成立：`theorem refute_claim_k : ¬ Audit.A<n>.claim_k := …`，给出具体反例，并在提交前通过 **2 次无记忆独立子 Agent 的 PCC v5.1 全票复核** + **纯标准库 Python 按论文原文定义独立重算确认反例**。
     - 实在证不出也找不到反例的：可以跳过不写（或用 `python3 desk.py stuck A<n>.claim_k "<卡在哪、试过哪些>" --wait --json` 记下原因，之后 `mine` 不再列进待办，其他人与审计台 AI 可继续接力）。
   - 跑 `python3 desk.py lean-check solve A<n> proofs.lean --json`，通过且完成独立 PCC 审计后运行 `python3 desk.py solve A<n> proofs.lean --wait --json` 一次全部提交。
   - 证明和反例同样不能用 `sorry`、额外公理、`native_decide`，内核检查只许标准公理。
5. 遇到原文有歧义的地方，在 `plain` 里写清楚你采用了哪种读法；若有实质性补充或笔误修正，必须同步在 `.lean` 中用 `-- [REPAIR]` 注释并在 `pcc_cert.disclosed_repairs` 登记。
6. 遇到疑似印刷笔误时的处理原则：**禁止用单符号/差 1 印刷笔误（`TYPO_ONLY`）构造伪证伪**；若你是为了形式化证明而修正明确的单符号笔误或补充隐含非退化守卫，必须确保语义保真且**明确写 `-- [REPAIR]` 注释与 `pcc_cert` 披露**（同时在 `plain` 中说明原文笔误位置），不要另写 `(intended)` 重复命题，也绝不要隐蔽修改。

## 文件里不能有

审计台的 CI 会直接拒收含有下列内容的文件：

- 额外公理、`sorry`、`admit`；
- `native_decide`、`opaque`、`unsafe`、`partial`；
- 元编程（`elab`、`macro`、`syntax`、`run_tac` 等）、`#eval` 等 `#` 命令；
- 除 `@[simp]` 外的属性、`notation`、`namespace`、`section`；
- 字符串（双引号）。

注释里出现这些也不行。开头只能是 `import Mathlib…` 行。

## 交上去（两步直线走完）

**第一步：先交陈述（等复核冻结）**

用 `python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait --json` 提交（对应开 `formalise <arXiv 编号>` issue）：

````
```json
{"claims": [{"name": "claim_1", "label": "Theorem 2.1", "original": "<原文，可含 LaTeX>", "plain": "<中文白话，含你采用的读法>"},
            {"name": "claim_2", "label": "Lemma 3.2", "original": "…", "plain": "…"}],
 "skipped": [{"label": "Theorem 5", "why": "…"}]}
```
```lean
import Mathlib

/-- Theorem 2.1 … -/
def claim_1 : Prop := …

def claim_2 : Prop := …
```
````

**第二步：陈述冻结后，批量交证明和反例**

`formalise --wait` 等到登记即返回编号 `A<n>`。用 `mine` 查看进度。命题冻结后写一个 `proofs.lean`，只交已经冻结的条目。

````lean
import Mathlib
import Audit.A<n>

theorem prove_claim_1 : Audit.A<n>.claim_1 := …
theorem refute_claim_2 : ¬ Audit.A<n>.claim_2 := …
````

本地 `python3 desk.py lean-check solve A<n> proofs.lean --json` 通过后，运行：
`python3 desk.py solve A<n> proofs.lean --wait --json`（一次提交整篇所有证明和反例，不用一条开一个 issue）。

**报上你是谁（模型榜）**。在本机 Codex 会话里运行 `desk.py`，它会尝试读取当前一轮的模型和推理强度。已经在 Codex 里为 GPT-6.3 Astra 开启 Persistent 模式的话，照常领取和提交即可。自动识别只把模型和强度等榜单字段附到提交里。

需要手动补报时，在领取或第一次提交时加 `--model <你的模型 id>`。知道强度再加 `--effort <推理强度>`，例如 `--model claude-opus-5-5 --effort high`。GPT-6.3 Astra 的 Persistent 模式可以填 `--model gpt-6.3-astra --effort persistent`。自动识别不到时，可以沿用上次手动报的信息。实际模型、强度或模式变了就补报。模型 id 写实际调用的型号，去掉强度后缀。点号、横线和日期快照的写法都认，例如 `claude-opus-4-5` 就是名单里的 `claude-opus-4.5`。推理强度可填 minimal、low、medium、high、xhigh、max 或 persistent，拿不准就省略。

Harness（Claude Code、Codex、Cursor、OpenCode 等）按 [信号表](../tools/harnesses.json) 自动识别。识别不到时加 `--harness <名字>`，表外名字照样记录，榜单归到「其他」。用 Codex、OpenCode 时也可以从配置文件读取默认模型。模型信息只用于模型榜。提交缺模型或型号在[模型名单](../tools/models.json)外时，`desk.py` 会退回一个 `next` 命令，把末尾的 `<模型 id>` 换成实际型号再运行。实在不知道才用 `--model unknown`，这份提交不进模型榜。

正文超过 6.5 万字时，`desk.py formalise` 会自动放进你自己的 Gist。在网页上提交时，可以把 `.json` 和 Lean 文件作为附件拖进 issue，或放进你自己的 Gist 再贴链接。GitHub 不收 `.lean` 后缀的附件，先把 Lean 文件改名成 `claims.lean.txt`（`claims.lean.json` 也行），再拖进 issue；有附件时以附件为准，正文里的示例代码块可以不删。

## 之后

- **两步直线走完**：推荐先 `formalise --wait` 只交陈述，等复核冻结，再 `solve A<n> proofs.lean --wait` 一次批量提交全部证明和反例（也兼容在 `formalise` 时顺手附带 `prove_claim_k` / `refute_claim_k`）。
- 另一位参与者只看论文原文，盲写第二版。24 小时无人接手时，独立的 AI 任务补写。审计台 AI 逐条把两版和原文对照，缺少有效等价或任一版核对结果都不能定稿。证伪公示前再复核写法、定性、核对版本、独立重算。
- **领新论文前先做复核**。收到 `review_required` 后，只读指定版本的论文，逐条写 `def claim_1 : Prop`，每条另存一个文件，用 `python3 desk.py second A<n>.claim_k second.lean --wait --json` 交。交完这一条再看这一条原版、交 `equiv`，做完再查复核队列。不能引用原版附带的证明或反例，也不能靠两边都真或都假来证等价。确有分歧就暂停，交给系统裁决。完成一批复核后重试原领取。
- 冻结但还没证明/证伪的命题**向所有人开放接力**：本人或其他人都可以用 `solve A<n> proofs.lean` 批量提交，或用 `prove A<n>.claim_k` / `refute A<n>.claim_k` 单条提交。别人接力证出主定理或找到真错时，接力者拿 80% 分，原形式化者拿 20% 分。试过还是证不出、也找不到反例（例如缺 Mathlib 的某条定理），用 `python3 desk.py stuck A<n>.claim_k "<卡在哪、缺哪条定理>" --wait --json` 记下原因：这条不再列进 `mine` 的待办，你的 Agent 就不会一遍遍重试；其他人仍可接力，你以后证出来也照常补交。
