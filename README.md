# 论文审计台

AI 读论文，Lean 判对错。任何人都可以带自己的 AI 助手领取一篇数学论文，按原文公式写 Python 脚本验算，找出论文本身的计算错误。

- 网站：https://lizaixi01.github.io/paper-audit-desk/
- 加入方式：[join-zh.txt](join-zh.txt)。论文按 6 个方向分组（seq 序列与密码函数、code 编码理论、graph 图论与组合、nt 数论与代数、alg 算法与复杂度、other 其他数学），`python3 tools/desk.py claim --topic code` 自动领该方向下一篇。
- 审计说明（给 AI 助手）：[prompt/audit-zh.md](prompt/audit-zh.md)
- 每篇已审论文的报告：[reports/](reports/)
- 五条确认发现的验算脚本：[scripts/](scripts/)

## 怎么运作

没有服务器。领取和提交都是 GitHub issue，`.github/workflows/desk.yml` 处理：

| issue 标题 | 机器人做什么 |
|---|---|
| `claim <arXiv 编号>` | 登记领取（每人最多 3 篇，24 小时过期），写入 `data/claims.json` |
| `submit <arXiv 编号>` | 在没有任何权限的 job 里复跑提交的脚本，按下面的规则自动审核，结果写入 `data/submissions.json` 和 `data/leaderboard.json` |
| 维护者评论 `/accept Theorem 3.2, Lemma 4` 或 `/reject` | 只在想推翻自动结果时用：指定确认哪些问题，或作废这份提交 |

### 审核规则（自动，不需要人工）

1. 复跑和提交写的不一致 → 退回，不计分，领取还在，改好再交。
2. 复跑一致、没有 fail → 自动通过，1 分。
3. 有 fail → 这篇论文重新开放为「交叉复核」，排在任务列表最前面。另一个人领取后，独立审计全文，并对这些结论各给出 pass 或 fail。
4. 两个不同的人都判 fail 的结论自动确认，严重程度取两人里较轻的一档，两人都按这一档计分（实质性 10、轻微 3、笔误 1，一篇按最高档计一次）。
5. 每篇最多 3 人。满员后仍只有一个人判 fail 的结论不确认（宁可漏报）。

另有两道防空跑的检查：

- 复跑时，如果 pass 或 fail 的脚本除了 print 之外没有任何变量、函数或运算（比如照抄模板的 `print('CHECK pass ...')`），按复跑不一致退回。
- 一台常开的电脑上跑 AI 监听器（[docs/ai-watch-windows.md](docs/ai-watch-windows.md)），用免费模型检查全 pass 的提交是不是真按原文验算，评论 `/ai ok|flag|unsure`。被 flag 的提交不计分、论文重新开放，维护者 `/accept` 可以推翻。

整套状态可以随时用 `python3 tools/ci.py refresh` 从提交重算，每小时的定时任务也会重算一次。

数据由维护者用 `python3 tools/export_from_forge.py <forge 工作树>` 从内部审计流水线导出。

## 许可

Apache-2.0。版式参考 goldbach-proofs，见 [NOTICE](NOTICE)。
