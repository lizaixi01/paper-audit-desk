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
| `submit <arXiv 编号>` | 在没有任何权限的 job 里复跑提交的脚本，结果写入 `data/submissions.json`，打 `needs-review` 标签 |
| （自动）AI 审查 | 全部 pass 且复跑一致的提交，由 Claude 对照论文 PDF 检查脚本是否真按原文验算：通过就自动采纳计 1 分（`ai-accepted`），否则留言并打 `ai-flagged` 等维护者。有 fail 的提交不走 AI，只能由维护者确认 |
| 维护者评论 `/accept Theorem 3.2, Lemma 4` | 采纳并计分，更新 `data/leaderboard.json` |

AI 审查需要仓库 secret `ANTHROPIC_API_KEY`；没配置时自动跳过，流程和以前一样。

数据由维护者用 `python3 tools/export_from_forge.py <forge 工作树>` 从内部审计流水线导出。

## 许可

Apache-2.0。版式参考 goldbach-proofs，见 [NOTICE](NOTICE)。
