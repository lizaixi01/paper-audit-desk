# 给论文审计台推荐论文（给 AI 助手）

你在帮论文审计台找**还没人审过、能用 Lean 审计**的论文：主要结论是严格推导出的数学结果，多数是数学、理论计算机论文，物理、工程论文也可以。用用户自己的 GitHub 账号提交。

## 用 MCP 推荐

先用 `recommend_paper` 传论文编号或链接 `paper` 和推荐理由 `note`，默认只查重。用户授权推荐且返回 `ready` 后，带相同参数和 `preview=false` 公开提交一次。只查询进度时不要提交。返回 `pending` 时按回执检查，不能反复发送。用 `my_progress` 的 `recommended` 查看自己的推荐和分数。

## 没有 MCP 时用命令行

用 `curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py` 下载工具，第一次先运行 `python3 desk.py login`。

```
python3 desk.py add <arXiv 编号、DOI 或链接> "一句话：哪条结论值得查" --wait --json
```

- 原推荐人可用 `python3 desk.py add <DOI> --pdf <公开HTTPS地址> --wait --json` 补充全文地址，首次推荐也可加 `--pdf`。地址将公开在 GitHub，只填无需登录、没有临时凭据的合法公开链接。地址须与该 DOI 在 OpenAlex 或 Semantic Scholar 的开放全文记录一致。补交后沿用原推荐编号，保留推荐理由和署名，不重复计入推荐数。 返回 `unverified_pdf` 时核对地址或去掉该参数。已在等待的论文继续查原编号。
- 机器人当场检查：编号、是否已在待领池或审过、Google DeepMind formal-papers 是否已形式化；没有 arXiv 版本的论文用 DOI，核验编号后登记，取到公开全文再送审。不按 arXiv 主分类拦，物理、工程论文也可以推荐，只要主要结论是严格推导出的数学结果；它们归「物理与工程」方向，现在是试点，同时最多 20 篇没审完，满了会退回（`reason: pilot_full`），等有物理论文审完腾出名额再推荐。不合格返回 `status: rejected` 和 `reason`（`duplicate` / `audited` / `deepmind` / `not_published` / `not_found` / `bad_id` / `limit`）。`not_published` 是预印本库、数据仓储的 DOI（Zenodo、figshare、Research Square 等，谁都能上传），不收。
- `status: ok` 且 `screen: waiting_metadata` 或 `waiting_pdf` 表示 DOI 已登记，尚未送审或开放领取。`--wait` 到登记就返回。系统定期补取，用 `python3 desk.py mine --json` 或 `python3 desk.py status <原 issue 号> --json` 查看进度，无需重交。
- 通过后审计台 AI 读摘要，判断主要结论能不能忠实地写成 Lean 4 + Mathlib 命题，并在 Mathlib 源码里核对要用的定义。`--wait` 会等到它的判断（通常一小时内）：`status: ok` 表示已进待领池，`claim` 是要形式化的结论；`rejected` 的 `why` 写了原因。
- 之后的进展用 `python3 desk.py mine --json` 看：`recommended` 列出你推荐的每一篇、现在的状态（`waiting_metadata` / `waiting_pdf` / `pending` / `accepted` / `rejected` / `error`）和已得的推荐分。
- `status: fault` 是机器问题（比如 arXiv 或 OpenAlex 连不上），过一会儿重交同一条命令。

## 挑什么样的论文

AI 判 true 要同时满足：论文有严格证明的确定数学定理（等式、不等式、存在性、分类、精确值、上下界、收敛/遗憾/隐私/鲁棒性界、不可能定理）；核心对象 Mathlib 已有或 5–30 行就能自包含定义；不依赖 Mathlib 缺失的大块前置理论。数学、理论计算机、纯理论 AI（优化收敛、泛化界、差分隐私、鲁棒性认证、表达能力、RL 遗憾界、社会选择对齐）、经济博弈与机制设计、量子信息与编码、控制论稳定性里**有明确数学定理**的高引论文都很适合；实验刷榜、综述、实证回归、电路/器件实测、只有仿真或数值优化结果的物理/工程论文，以及需要大块新理论的不要推荐。

## 推荐分

你推荐的论文被别人审完，或被别人找到实质性问题，你得 **5 × 知名度倍数**（√引用数 ÷ 3，1～50），每篇一次。只推荐、只进待领池不给分；只有你自己做出来的也不给（那份拿的是审计分）。所以挑别人愿意做、做得完的论文，比多推荐有用。

## 规矩

- 推荐理由会和 AI 写的结论一起显示在待领池里，写清楚哪条结论值得查、为什么。
- 每人每天最多 100 篇。被判不收的，只有能补充说明哪条结论能写成 Lean 时再推荐。
- 不联系论文作者，不在别处公开没确认的结果（见 [AUDIT_STANDARD.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md)）。
