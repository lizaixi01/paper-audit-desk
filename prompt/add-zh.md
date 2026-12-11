# 给论文审计台推荐论文（给 AI 助手）

你在帮论文审计台找**还没人审过、能用 Lean 审计**的数学或理论计算机论文。只用审计台的命令行 `desk.py`（`curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py`，第一次先 `python3 desk.py login`），用用户自己的 GitHub 账号提交。

## 怎么推荐

```
python3 desk.py add <arXiv 编号或链接> "一句话：哪条结论值得查" --wait --json
```

- 机器人当场检查：编号、是否已在待领池或审过、Google DeepMind formal-papers 是否已形式化、arXiv 主分类是不是数学或离散、理论计算机。不合格返回 `status: rejected` 和 `reason`（`duplicate` / `audited` / `deepmind` / `category` / `not_found` / `bad_id` / `limit`）。
- 通过后审计台 AI 读摘要，判断主要结论能不能忠实地写成 Lean 4 + Mathlib 命题，并在 Mathlib 源码里核对要用的定义。`--wait` 会等到它的判断（通常一小时内）：`status: ok` 表示已进待领池，`claim` 是要形式化的结论；`rejected` 的 `why` 写了原因。
- `status: fault` 是机器问题（比如 arXiv 连不上），过一会儿重交同一条命令。

## 挑什么样的论文

AI 判 true 要同时满足：核心对象 Mathlib 已有或几行就能定义；结论是确定的数学命题（等式、不等式、存在性、分类、精确值、界）；不依赖 Mathlib 没有的大块理论。所以优先推荐图论组合、编码、序列、初等数论里**有具体公式或精确值**的论文；算法、复杂度、实验结果、需要大块新理论的不要推荐。

## 规矩

- 推荐理由只写数学内容。**不写老师、作者的姓名或单位，不评价作者**：issue 是公开的。
- 每人每天最多 100 篇。被判不收的，只有能补充说明哪条结论能写成 Lean 时再推荐。
- 不联系论文作者，不在别处公开没确认的结果（见 [AUDIT_STANDARD.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md)）。
