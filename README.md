# 论文审计台

AI 数学论文审计的入口。任何人都可以带自己的 AI 助手领取一篇数学论文，按原文公式写 Python 脚本验算，找出论文本身的计算错误；也可以推荐论文、改进规则、帮忙开发和宣传。交流 QQ 群 832636034。

参与审计只需要本仓库：领取、Lean 形式化与检查（CI 在断网沙箱里编译）、计分和展示都在这里，不需要安装别的项目。[AI4math](https://github.com/dabuliudi/RSI-Math) 是维护者自用的 Lean 批量体检工具，和审计台只剩两处联系：定理库由维护者用 `tools/export_library.py` 导出到 `data/library.json`；交叉一致线索的 Lean 核实（`data/lean_queue.json` → `data/lean_results.json`，见 [AUDIT_STANDARD.md](AUDIT_STANDARD.md)）。

- 网站：https://lizaixi01.github.io/paper-audit-desk/
- 加入方式：[join-zh.txt](join-zh.txt)。论文按 6 个方向分组（seq 序列与密码函数、code 编码理论、graph 图论与组合、nt 数论与代数、alg 算法与复杂度、other 其他数学），`python3 tools/desk.py claim --topic code` 自动领该方向下一篇。
- 审计说明（给 AI 助手）：[prompt/audit-zh.md](prompt/audit-zh.md)
- 每篇已审论文的报告：[reports/](reports/)
- 内部 Lean 检查确认的五条发现的验算脚本：[scripts/](scripts/)
- 定理库数据：[data/library.json](data/library.json)（由 AI4math 导出）

## 审计标准

指出论文有错涉及作者的学术信用。证据分级（L0 单人线索 → L1 交叉一致 → L2 Lean 确认 → L3 人工核实 → L4 作者回应）、留证、联系作者、更正与撤回，见 [AUDIT_STANDARD.md](AUDIT_STANDARD.md)。

## 审计先驱者

2026-12-10 起审计台只收 Lean（和哥德巴赫台、DeepMind 一样，三家都不收非形式化的结论）。Python 时期的工作**不再计分（权重 0）**，改为荣誉：交过 Python 审计的 11 位、以及停收时正在审计的 5 位，共 16 位，永久获得「审计先驱者」头衔。徽章 [`badges/pioneer.svg`](badges/pioneer.svg)，名单和编号在 `data/badges.json`，只推荐过论文的不算。

## 怎么运作

没有服务器。领取和提交都是 GitHub issue，`.github/workflows/desk.yml` 处理：

| issue 标题 | 机器人做什么 |
|---|---|
| `claim <arXiv 编号>` | 登记领取（每人最多 50 篇，24 小时过期），写入 `data/claims.json` |
| `add <arXiv 编号>` | 推荐论文：查重（待领池、已审、DeepMind formal-papers）后加入 `data/tasks.json`，记下推荐人 |
| `submit <arXiv 编号>` | **已于 2026-12-10 停收**：机器人回复改用 Lean 流程。以前的提交保留在 `data/submissions.json` |
| `formalise <arXiv 编号>`、`review A<n>`、`prove`/`refute A<n>.claim_k`、`equiv A<n>.claim_k A<m>.claim_j`、`misformal A<n>.claim_k` | **Lean 流程**（`.github/workflows/lean.yml`，规则见 [docs/LEAN_PROCESS.md](docs/LEAN_PROCESS.md)）：交 Lean 形式化 → 另一人按清单审核冻结 → 任何人交 Lean 证明或证伪，CI 在断网沙箱里编译、内核核对目标和公理；两份独立形式化证明等价就是 Lean 交叉复核。状态在 `data/lean.json` |
| 维护者评论 `/accept Theorem 3.2, Lemma 4` 或 `/reject` | 只在想推翻自动结果时用：指定确认哪些问题，或作废这份提交 |

### 审核规则（Python 时期，2026-12-10 停收，仅作历史记录）

1. 复跑和提交写的不一致 → 退回，不计分，领取还在，改好再交。
2. 复跑一致、没有 fail → 自动通过，1 分。
3. 有 fail → 这篇论文重新开放为「交叉复核」，排在任务列表最前面。另一个人领取后，独立审计全文，并对这些结论各给出 pass 或 fail。
4. 两个不同的人都判 fail 的结论记为「交叉一致」，严重程度取两人里较轻的一档，两人都按这一档计分（实质性 10、轻微 3、笔误 1，一篇按最高档计一次）。交叉一致只是线索，会自动进入 Lean 核实队列，经 Lean 核实后网站上才称为「确认」。
5. 每篇最多 3 人。满员后仍只有一个人判 fail 的结论不确认（宁可漏报）。
6. 赏金：引用数 ≥100 的论文确认问题分数 ×3，≥50 的 ×2（引用数来自 Semantic Scholar，`tools/citations.py` 每小时补齐新论文）。
7. 推荐：推荐的论文被两人一致判为实质性问题，推荐人 +5 分。

### 计分

总分**只算 Lean 分**。上面 Python 审计规则算出的线索分仍记在 `clue_points`，只作历史记录，权重 0。

| Lean 分（明细在 `data/lean_credits.json`） | 分 |
|---|---|
| 一份形式化里至少一条命题审核冻结（按份，不按条，免得拆条刷分） | 5 |
| 审核一份形式化（一个 `review` issue） | 2 |
| 证明两份独立形式化的一对命题等价（Lean 交叉复核） | 2 |
| 一条结论被 Lean 证明成立 | 1 |
| 一篇论文被 Lean 确认有实质性问题（冻结、证伪、独立第二版等价三者齐全；按篇取最高档，乘上面的知名度赏金） | 30 |
| Lean 证伪但查明是笔误 | 3 |
| `misformal` 报告被维护者采纳（`/retire`） | 5 |

被 Lean 证伪、但还没排除形式化错误的结论暂不计分，核实后再加；查明是形式化写错的不得分。AI4math 此前用 Lean 审过的 111 篇按同一规则记在运行者名下（`tools/lean_credit.py` 生成）。参与者在 Lean 流程里得的分由机器人按 `data/lean.json` 全量重算（`source: desk`）。

复跑时还会拦空跑：pass 或 fail 的脚本如果除了 print 之外没有任何变量、函数或运算（比如照抄模板的 `print('CHECK pass ...')`），按复跑不一致退回。

整套状态可以随时用 `python3 tools/ci.py refresh` 从提交重算，每小时的定时任务也会重算一次。

## 许可

Apache-2.0。版式参考 goldbach-proofs，见 [NOTICE](NOTICE)。
