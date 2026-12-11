# 审计台的 Lean 流程

参与者交的是 Lean，不是 Python。**只交一次**：把论文的结论写成 Lean 命题，认为有问题的那几条，在同一个文件里附上 Lean 反例。之后的审核、第二版、等价、定性、核对版本、重算都由审计台 AI 在 CI 里自动完成，不需要维护者出手。

**一个人就能走完全程。** Lean 内核能检查的步骤（证明、证伪、等价）谁做都一样，形式化者可以自己证伪自己的命题。内核检查不了的只有一件事：Lean 命题是否忠实于原文。这一步要独立的一方，由**审计台 AI** 担任（见「审计台 AI」一节）：它由 CI 运行，提交者控制不了，比要求"另一个账号"更可靠，因为另一个账号可能就是同一个人。

| 步骤 | 谁做 |
|---|---|
| 1. 形式化，附带反例（或证明） | 参与者，**一次提交** |
| 2. 编译检查 | CI，断网从零编译，核对附带的反例的类型就是 `¬ claim_k`、只用标准公理 |
| 3. 审核、冻结 | 审计台 AI（只看原文和 Lean）；冻结的同时，附带的反例生效。判 problem 的，反例不算数 |
| 4. 独立第二版 | 审计台 AI 不看原来的 Lean、只按原文盲写，在沙箱里编译 |
| 5. 证明两版等价 | 审计台 AI 先试；证不出就开放给任何人（第二版的分归证出的人） |
| 6. 自动关卡 | 审计台 AI：两次定性、核对 arXiv 最新版、Python 重算反例、写事实句；公示 7 天后进展示厅 |

单独的 `prove`、`refute`、`equiv` 提交照样保留：别人可以证明或证伪已冻结、还没有结果的命题，也可以补 AI 没证出的等价。

**「Lean 确认」（L2，[审计标准](../AUDIT_STANDARD.md)第 2 节）的条件：**

1. 命题已经冻结（审核通过）；
2. 它的否定被 Lean 证明了；
3. 一份独立写的第二版（另一个人写的，或审计台 AI 盲写的）与它被 Lean 证明等价；
4. arXiv 最新版就是形式化依据的版本，或者新版本里这条没改（审计台 AI 读新版核对）。

进**展示厅**还要过自动关卡、公示 7 天，见「自动关卡」一节。

第 3 条就是 **Lean 交叉复核**。两方独立读同一篇论文，各自写成 Lean，再由内核判定两版说的是同一件事。如果两方读错，只有读错的方式一样才会漏过。但明显的笔误正是最容易以同样方式"读错"的地方：两方都顺手补对，两版仍然等价。所以等价通过不能代替审核对照印刷版（第二段的 `as_printed`）。

流程是这三家做法的组合：

- [哥德巴赫台](https://github.com/CGandGameEngineLearner/goldbach-proofs)：冻结命题、CI 判定、文本守卫、隔离沙箱、公理白名单；
- [DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)：审核清单、形式化错误报告、改错出新版本；
- [DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers)：记录 arXiv 版本、公理清单由机器从编译结果读、前提能被满足。

三家都没有做「两人独立形式化 + 内核判定等价」，这一步是我们加的。

## 版本

- Lean `v4.36.0`，Mathlib `fc4f59e5`（v4.36.0）。和哥德巴赫台、DeepMind Formal Papers 一致，环境和缓存可以共用。
- 版本写在 `lean/lean-toolchain`、`lean/lakefile.toml`、`lean/lake-manifest.json`。不要运行 `lake update`。
- 升级时整批进行：已冻结的命题和已通过的证明在新版本上重新编译。证明编不过就只修证明；命题编不过就按「改错」处理。

## 第一段：形式化

开 issue，标题 `formalise <arXiv 编号>`。正文两块：

- ```` ```json ````：

  ```json
  {"claims": [{"name": "claim_1", "label": "Theorem 2.1", "original": "<原文，可含 LaTeX>", "plain": "<中文白话>"}],
   "skipped": [{"label": "Theorem 5", "why": "要用 Mathlib 没有的 Sobolev 空间"}]}
  ```

  版本由论文池定：领取时审计台记下 arXiv 最新版，照这一版写，meta.json 不用写 `version`。

  **一条都写不出时**（比如论文的核心概念 Mathlib 里没有），`claims` 写成空列表，在 `skipped` 里逐条写明原因，不用交 Lean 文件。机器人记下这份「暂时没法形式化」的记录（不计分），并在待领池里给论文打上标记：排到最后，`desk.py tasks` 默认不列出（加 `--all` 才列）。要另一位参与者独立判断也全部跳过，或维护者在该 issue 下评论 `/unformalisable`，论文才移出待领池；同一个人交两次不算。之后有人写出命题，标记自动撤掉；已移出的论文可以开 `add <arXiv 编号>` 推荐回来。
- ```` ```lean ````：一个文件，开头只能 `import Mathlib…`。每条结论写一个 `def claim_k : Prop := …`，可以有辅助定义。机器人会把它包进命名空间 `Audit.A<issue 号>`，并加上 `autoImplicit false`。

  **认为某条有问题**，就在同一个文件里附上反例：`theorem refute_claim_k : ¬ claim_k := …`。已经证出成立的，可以附 `theorem prove_claim_k : claim_k := …`。每条最多附一个。附带的反例在命题**冻结时**才生效（审计台 AI 审核判 ok）；判 problem 的，反例不算数，因为错的是形式化，不是论文。所以照印刷版写最重要：顺手改对了，反例就没了；写歪了，审核和第二版会拦下。

正文超过 6.5 万字时，`python3 tools/desk.py formalise` 会自动把两个文件放进你自己的 Gist。在网页上提交时，JSON 可以作为 `.json` 附件，Lean 文件作为附件或放进 Gist。GitHub 不收 `.lean` 后缀的附件，先把 Lean 文件改名成 `claims.lean.txt`（`claims.lean.json` 也行），再拖进 issue；有附件时以附件为准，正文里的示例代码块可以不删。

CI 检查以下几点：

- 文本守卫通过；
- 编译通过；
- 每个 `claim_k` 的类型是 `Prop`；
- 用到的公理只有 `propext`、`Classical.choice`、`Quot.sound`。公理清单从编译结果读（`#print axioms`），不读文本；
- 附带的 `refute_claim_k`、`prove_claim_k`：内核核对类型就是 `¬ claim_k`、`claim_k`，公理同上。

通过后文件存为 `lean/Audit/A<issue 号>.lean`，每条命题的状态是「待审核」。

**同一篇论文欢迎多人独立形式化**：每份形式化有自己的编号，彼此独立。独立的第二版是 Lean 确认的必要条件。

## 第二段：审核与冻结

形式化记录下来后，**审计台 AI 自动审核**，几分钟内把结论回复在 formalise issue 里。它只看论文 LaTeX 源文件（形式化依据的那个 arXiv 版本）和去掉注释的 Lean 文件，不看形式化者写的 `original`、`plain` 和 Lean 注释，按下面的清单逐条写读回、判 `ok` 或 `problem`。判 `ok` 的命题冻结；判 `problem` 的是「有争议」，回复里写着哪里不对。

- 觉得 AI 判错了：改好后重新 `formalise`，或者请维护者在 formalise issue 下评论 `/freeze claim_k` 推翻。
- AI 没能审核（没配密钥、论文只有 PDF 等）时，回复会说明，这份形式化等人工审核。

**人工审核**（可选）：别人开 issue，标题 `review A<n>`，正文 ```` ```json ````：

```json
{"claims": {"claim_1": {"verdict": "ok", "checklist": {"quantifiers": true, "bounds": true, "hypotheses": true,
  "conventions": true, "definitions": true, "satisfiable": true, "junk_values": true, "as_printed": true},
  "readback": "对每个 n ≥ 3，C₃□C_n 的 2-距离支配数等于 ⌈n/2⌉", "note": "…"},
            "claim_2": {"verdict": "problem", "note": "原文要求 n ≥ 3，形式化漏了"}}}
```

审核清单改编自 DeepMind Formal Conjectures 的 `STATEMENTS.md`。最后一项 `as_printed` 是我们加的。判 `ok` 必须**八项全勾**，并且写 `readback`：

| 项 | 要核对的 |
|---|---|
| quantifiers | 量词的顺序和范围与原文一致；原文说对所有 n，Lean 不能只在几个 n 上检查 |
| bounds | 严格 / 非严格不等号、边界与原文一致 |
| hypotheses | 假设齐全，蕴含方向没有反 |
| conventions | 论文的全局约定、记号、默认条件都带上了 |
| definitions | 定义没有读错（下标、归一化、符号指什么） |
| satisfiable | 前提能被满足，命题不是空洞成立 |
| junk_values | 没有落进除以 0、自然数减法、`sInf ∅` 之类的默认值陷阱 |
| as_printed | 照印刷版写，没有顺手改掉原文的笔误（漏项、重复的下标、写错的常数都要原样保留） |

**读回（`readback`）**：审核人不看形式化者的 `plain`，自己把 Lean 命题逐字读回成白话：变量是什么类型、量词按什么顺序、前提有哪些、边界算不算、下标指什么。然后把原文、Lean、读回三者逐项对照。`readback` 至少 10 个字；和 `plain` 一样（去掉空白和标点后）的不算数。`plain` 说的是形式化者想写什么，Lean 里实际写的可能不是这样。

审核的顺序：**先只看原文和 Lean，写好 `readback`；写完再看 `plain`**，核对形式化者对歧义的读法是否合理、有没有标出疑似笔误。`plain` 不是审核的依据，它留着是给不读 Lean 的人看，并记下形式化者为什么这么写。

**为什么要 `as_printed`**：Lean 只检查实际写下的那一版命题。论文常有明显的笔误，比如某个集合的末项重复写成 $S_j$、漏了 $S_{j+2}$。形式化者很容易下意识补上，这样一来，按印刷版本该证伪的命题就成立了，笔误也就消失了。审计要找的是**印刷版**有没有问题：照印刷版写，在 `plain` 里指出疑似笔误；想同时检查作者本意，另写一条 `claim`，`label` 末尾加 `(intended)`。发现形式化者把原文改对了，就判 `problem`，哪怕改后的版本"更对"。

- 一份 `ok` 就**冻结**（AI 的也算）。冻结之前有人判 `problem`，状态就是「有争议」，不能证明也不能证伪。形式化者可以改好后重新 `formalise`，新的一份有新编号。
- 不能审核自己的形式化。
- 冻结后永不修改。

## 第三段：证明、证伪、等价

| issue 标题 | 正文里的 `theorem solution` 的类型 |
|---|---|
| `prove A<n>.claim_k` | `Audit.A<n>.claim_k` |
| `refute A<n>.claim_k` | `¬ Audit.A<n>.claim_k` |
| `equiv A<n>.claim_k A<m>.claim_j` | `Audit.A<n>.claim_k ↔ Audit.A<m>.claim_j` |

正文是一个 ```` ```lean ```` 文件，开头 `import Mathlib`。要用到的 `Audit.A<n>` 模块由机器人自动 import。

CI 判定：

- 目标命题从**主分支上已提交的** `lean/Audit/A<n>.lean` 读，不从提交里读；
- 内核核对 `solution` 的类型就是目标（`example : <目标> := solution`）；
- 公理清单从编译结果读，只许三个标准公理；
- 超时或机器故障记为「检查出错」，不算失败、不扣分，可以重交。

各类提交的条件：

- 证明、证伪：只对**已冻结**的命题；同一条命题**最先通过的那份算数**，不需要领取。形式化者自己也可以交。
- 等价：两条命题必须来自同一篇论文、两份不同的形式化。等价可以在冻结之前证。两份形式化出自不同的作者（审计台 AI 也算一方），才算独立。

## 审计台 AI

审计台自己运行一个 AI（`tools/ai_desk.py`，模型由维护者配置），账号名 `desk-ai`，不计分。lean 工作流每跑完一次它就巡检一轮，另外每小时一轮兜底（`.github/workflows/desk-ai.yml`）。每一轮按顺序做三件事，前一步的结果同一轮就能用：

1. **审核**：见第二段。
2. **第二版和等价**：命题被证伪后，AI 只拿到论文原文和结论编号（例如 `Lemma 2`；形式化者引的原文只用来定位是哪一条），**不给它原来的 Lean**，照印刷版写一版，记为 `A<n>s<k>.claim_1`（`A<n>.claim_k` 的第二版），状态 `second`，在断网沙箱里编译。然后 AI 尝试证明两版等价，内核核对。证出来，这条就是 Lean 确认；证不出，回复在证伪 issue 里，任何人交 `equiv A<n>.claim_k A<n>s<k>.claim_1`。AI 写的第二版不能拿来单独证明或证伪。
3. **自动关卡**：见下一节。

**两个模型**：主模型 Step（按量付费）做审核，也就是冻结的关口，以及第一次定性。另一家的免费模型（默认 OpenRouter 上的 `meta/muse-ember-1.1:free`）用在两类地方：一是要"换一个人看"的地方，包括复审和第二次定性，两次定性出自两家的模型，比同一个模型换提示更独立；二是结果由内核或沙箱核对的活，包括第二版、等价证明、Python 重算、核对版本，先用免费模型试，不行再用 Step。免费模型没配、出错或限流时，全部改用 Step。每轮各模型调用了几次，记在 `data/ai_usage.json` 的 `calls`。

编译不过、模型出错时，带上报错再试，每件事最多 3 次；整轮失败的，下一轮再试，最多 3 轮。AI 跑在没有仓库权限的 job 里，只拿模型密钥；它写的 Lean 和 Python 由断网、没有密钥的系统用户运行；Lean 注释在交给它之前删掉，论文和 Lean 都只当数据。它的结论由有写权限的 job 按和人工提交一样的规则校验后记录（判 `ok` 也要八项全勾、写读回；Lean 再过一次文本守卫）。

## 自动关卡（代替维护者）

Lean 确认的问题，进展示厅之前还要过四道自动关卡，任何一道没过就不公开：

1. **定性跑两次**：AI 用两种不同的提示，各自独立判断是**笔误**（作者本意成立，只是符号、下标、常数写错）还是**实质性**错误，写出理由。两次一致就采用；不一致按较轻的「笔误」记，并标「定性有分歧」。拿不准时判笔误。宁可漏报。
2. **核对版本**：arXiv 最新版就是形式化依据的版本，直接通过。有新版本时，AI 读新版源文件，判断这条是否改过：改过的记为「已在 vN 改正」，不进展示厅。
3. **独立重算**：AI 按**论文**的定义（不是 Lean）写一段只用标准库的 Python，重新算一遍反例，在断网沙箱里运行，最后一行必须是 `CONFIRMED`。Lean 核对的是形式化后的命题，这一步按原文算；两边都说错才算错。
4. **公示 7 天**：网站显示「Lean 确认 · 公示中」，7 天后自动进展示厅。公示期间有人开 `misformal`，这条自动暂停，等维护者处理。

展示厅里的说明由 AI 写成固定格式的事实句（「按论文第 X 节的 Y，在 … 时，… 应为 a，实际是 b」），不评价作者；超长或带评价性词语的不用。维护者仍然可以评论 `/misprint`、`/substantive` 推翻定性，`/checked` 直接放行。

通过的文件存为 `lean/Sub/S<issue 号>.lean`。

## 用命令行提交（给 Agent）

参与者几乎都用 Agent 提交，对 Agent 友好的硬性要求见 [AGENTS.md](../AGENTS.md)。`tools/desk.py` 每种提交都有对应命令，替你拼好 issue 标题和正文，正文太长时自动放进你自己的 Gist。每个命令都可以加 `--json`，只打印一个 JSON，`status` 是结果，`next` 是下一条命令：

```
python3 desk.py login                                            # 只第一次：打印设备码，人在浏览器里授权
python3 desk.py mine --json                                      # 每次开工先看：要你处理的、在等的、结束的
python3 desk.py claim <arXiv 编号> --wait --json                  # 独占领取
python3 desk.py lean-check formalise meta.json claims.lean       # 本地检查，含两个文件对不对得上
python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait --json   # 等到审计台 AI 审核完
python3 desk.py appeal A<n>.claim_k --wait --json                # 自己的命题被 AI 判 problem：复审一次
python3 desk.py prove A<n>.claim_k proof.lean --wait             # refute 同理；equiv 写两个命题编号
python3 desk.py misformal A<n>.claim_k "哪里和原文不一致"
python3 desk.py status <issue 号> [--wait]
```

退出码：0 成功 · 1 没通过、被拒或用法错 · 2 机器问题（可重交）· 3 还在等结果 · 4 有回复但读不出结论。单独下载的 `desk.py` 每小时最多查一次新版本，有就自己更新。

**一篇论文归一个人**：领取是独占的；第一个交了形式化（写出了命题）的人拥有这篇论文，之后只有他能再交形式化（被判 problem 后改好重交）。唯一的例外：一条命题被证伪、审计台 AI 3 轮都写不出第二版，别人可以不看原形式化、独立再写一份。命题冻结后 7 天内只有形式化者能交证明或证伪，之后开放给任何人。

**覆盖率**：形式化要覆盖整篇论文。审计台 AI 审核时顺便清点论文里所有带编号的定理、引理、命题、推论，每条要么写成了 `claim`，要么在 `skipped` 里写明了原因，才算覆盖。形式化分 = 5 × 覆盖比例（四舍五入）。没覆盖的结论会列在回复和 `mine` 里：7 天内重交一份补全的形式化，论文仍只归你，按最好的那份算；7 天后还没补的那几条开放给别人，别人只写这几条，按补上的条数拿形式化分（补上的条数 ÷ 论文结论总数 × 5）。写不出的结论诚实放进 `skipped` 也算覆盖。

**复审**：形式化者觉得审计台 AI 判 problem 判错了，可以开 `appeal A<n>.claim_k`（每条一次）。AI 换一种提示、只看原文和 Lean 重新审这一条，看不到原判词和申请理由；判 ok 就冻结，附带的证伪同时生效。

机器人的每条结论末尾有一行隐藏的 `<!-- desk-result {...} -->`。成功的结论写在 issue 正文末尾（改正文不发通知，免得每次都收邮件），出错和被拒的才发评论，`status` 读它并打印一行 JSON：`status` 为 `ok`（已记录）、`fail`（没通过检查）、`fault`（机器问题，可重交）、`rejected`（条件不符，比如还没冻结）或 `pending`（还没回复）。只认 `github-actions[bot]` 写的（正文里的只在最后一次是机器人改的时候才认，并且只看机器人追加的那一段）。审计台 AI 事后补的结论（`ai-review`、`ai-appeal`）也是机器人评论，`--wait` 按 kind 等它。

`lean-check` 要在本仓库的 clone 里运行才会编译（`lean/` 下先 `lake exe cache get`，目标命题要先 `git pull` 拿到）；单独下载的 `desk.py` 只做文本守卫，并在结果里说明跳过了编译。

## 形式化写错了怎么办

开 issue，标题 `misformal A<n>.claim_k`，写清楚哪里和原文不一致，最好附一个很短的 Lean 证明，说明命题变空洞或变义了。这照搬 DeepMind 的 misformalization 报告。

维护者核实后在该 issue 下评论 `/retire`，这条命题就作废：

- 基于它的证明和证伪不再计分，也不再算作论文的问题；
- 报告人得「更正」分；
- 正确的形式化重新 `formalise`，有新编号。

旧条目保留，不删也不改，和 DeepMind 的改错出新版本是同一个原则。

证伪通过后，维护者评论 `/misprint`（笔误，论文本意成立）或 `/substantive`（实质性问题，默认），给问题定性。已经有等价的第二版时，机器人同时查 arXiv：最新版就是形式化依据的版本，直接记为 Lean 确认、进展示厅；有新版本时，维护者看新版是否改了这条，没改就评论 `/checked`。

## 安全（只用 GitHub Actions）

工作流是 `.github/workflows/lean.yml`。

- **编译的 job 拿不到权限**：没有写权限，拿不到 token。Lean 以单独的系统用户 `outsider` 运行，这个用户被 iptables 断网。
- **记录与检查分开**：结论交给另一个有写权限、不编译任何东西的 job 记录。记录前核对 issue 正文（和 Gist）的哈希与检查时一致，检查后被改过就不记录。
- **文本守卫**照搬哥德巴赫台的禁用表，暂时禁止以下内容，以后有更好的办法再放开：
  - 额外公理、`sorry`/`admit`；
  - `native_decide`/`bv_decide`、`opaque`/`unsafe`/`partial`；
  - 元编程（`elab`、`macro`、`syntax`、`run_tac` 等）、`#` 命令；
  - 除 `@[simp]` 外的属性、除上限类之外的 `set_option`；
  - `notation`、`namespace`、`_root_`、双引号、控制字符。
- 一个提交只有一个 Lean 文件，最大 2 MiB。`import` 只许 Mathlib 和本题用到的 `Audit` 模块。

## 计分

| 做什么 | 分 |
|---|---|
| **证伪**一条冻结命题，问题被确认 | **20 × 赏金** |
| **独立第二版**：人写的给第二版作者；审计台 AI 写的给证出等价的人 | **10 × 赏金** |
| 被证伪那一版的**形式化者**（照印刷版写，问题才找得出来） | **5 × 赏金** |
| 证明一条冻结命题成立 | 3 |
| 形式化一篇论文（至少一条命题被冻结；每人每篇一次），**按覆盖率给** | 5 × 覆盖率 |
| 证明两份形式化的一对命题等价 | 2 |
| 人工审核，并且真的起了作用：它冻结了命题，或判 problem 的命题后来作废 | 2 |
| 指出形式化写错了（`misformal`），被采纳 | 5 |

- **赏金**：论文引用 ≥100 次 ×3，≥50 次 ×2，其余 ×1。
- **确认** = 命题冻结 + Lean 证伪 + 独立第二版与它证明等价。齐了以后各角色同时得分；之前不计分，免得误报。一个人做了几个角色就拿几份。只交一次、其余由 AI 完成时：形式化 5 + 证伪 20 × 赏金 + 形式化者 5 × 赏金；AI 写的第二版、AI 证的等价不给任何人分。
- **笔误**（自动关卡判定，维护者可以推翻：论文本意成立，只是符号、下标、常数写错）约按十分之一算：证伪 2、第二版 1、形式化者 1（都 × 赏金）。
- 每篇论文每人只算分最高的一条确认问题。审核判 ok 的命题后来因形式化写错被作废，这次审核不得分。审计台 AI 不计分。
- 规则在 `tools/ci.py` 的 `LEAN_POINTS`，每小时按 `data/lean.json` 全量重算，改了规则所有人一起重算。
- 一视同仁：总分只算按这个流程得的分。Lean 流程上线前内部流水线（AI4math）记的分只作「早期贡献」荣誉记录，不计分；那些论文要拿分，按这个流程重新走一遍。

Python 时期（2026-12-10 停收）的工作不计分，以「审计先驱者」徽章记录。

## Python 提交

先保留，作为线索来源，不计入「确认」。Lean 核实队列里的线索，优先用这套流程形式化、证伪。Lean 流程跑通一段时间后，再决定是否停收 Python 提交。
