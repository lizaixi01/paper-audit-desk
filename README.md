# 论文审计台

AI 数学论文审计的入口。任何人都可以带自己的 AI 助手领取一篇数学论文，把结论写成 Lean 命题，有错的附上 Lean 反例，提交一次；审核、第二版、等价由审计台 AI 完成。也可以推荐论文、改进规则、帮忙开发和宣传。交流 QQ 群 832636034。

参与审计只需要本仓库：领取、Lean 形式化与检查（CI 在断网沙箱里编译）、计分和展示都在这里，不需要安装别的项目。本仓库不依赖任何外部项目：交叉一致线索的 Lean 核实也走本仓库的公开流程，状态由 `data/lean.json` 自动推出（见 [AUDIT_STANDARD.md](AUDIT_STANDARD.md)）。任何 AI 或工具（包括维护者自己的）都用 `tools/desk.py` 开 issue 提交，和其他参与者一样。

- 网站：https://lizaixi01.github.io/paper-audit-desk/
- 加入方式：[join-zh.txt](join-zh.txt)。论文按 6 个方向分组（seq 序列与密码函数、code 编码理论、graph 图论与组合、nt 数论与代数、alg 算法与复杂度、other 其他数学），`python3 tools/desk.py claim --topic code` 自动领该方向下一篇。
- 审计说明（给 AI 助手）：[prompt/audit-zh.md](prompt/audit-zh.md)
- 每篇已审论文的报告：[reports/](reports/)
- 内部 Lean 检查确认的五条发现的验算脚本：[scripts/](scripts/)

## 前端（2026-12 品牌升级）

前端已迁到 `web/`：React 19 + Vite + TypeScript + Tailwind CSS 4，BrowserRouter（`basename` 按当前地址自适应：GitHub Pages 项目站挂在 `/paper-audit-desk` 下时是 `/paper-audit-desk`，Cloudflare 镜像挂在站点根时是 `''`；同一份构建产物两种挂法，地址栏都不再有 `#`），深色默认、可切亮色。

- 数据与页面解耦：运行时 `fetch(\`\${import.meta.env.BASE_URL}data/<name>.json\`, { cache: 'no-store' })`，JSON 不打进 JS bundle；`data/*.json` 更新不触发 Vite 构建。
- 路由：`/`、`/join`、`/findings`、`/lean`、`/results`、`/community`、`/user`；旧 `results.html`、`user.html` 等 `.html` 地址与上一版的 `#/…` 分享链接在启动时自动改写成正式路径，仍可用。
- 本地开发：`pnpm --dir web install`，`pnpm --dir web dev`，打开 `http://127.0.0.1:5173/paper-audit-desk/`。
- 构建与冒烟：`pnpm --dir web build`，`node tools/smoke_frontend.mjs`（自动拉起 `vite preview`）。
- SEO：构建末尾的 `web/scripts/prerender.mjs` 为 7 条路由各生成一份静态 HTML（`index.html`、`join.html`、…），每页有独立 title/description/canonical/OG/Twitter/JSON-LD 和可读摘要，另生成 `404.html`（noindex）、`sitemap.xml`、`robots.txt`；GitHub Pages 对 `/join` 直接返回 `join.html`，不执行 JS 的爬虫也能读到内容。Cloudflare 镜像的 worker 会把已带 `/paper-audit-desk` 前缀的请求原样转发、否则补一次前缀，所以镜像根路径和带前缀路径都能加载资源与路由；canonical 始终指向 github.io，避免镜像被当作重复站点收录。
- 发布：`deploy-web.yml` 只在 `web/**` 变更时构建并写 `gh-pages`；`sync-pages.yml` 只同步 `data/`、`reports/`、`badges/`、`scripts/`、`prompt/` 等静态内容。仓库 Pages 源需切到 `gh-pages`，见 [docs/DEPLOY_WEB.md](docs/DEPLOY_WEB.md)。
- 旧的根目录静态站已于 2026-12-12 发布切换后删除：根目录只留数据与文档，页面全部由 `web/` 构建产物提供；旧地址（`results.html?paper=…` 等）由构建期生成的同名静态页承接，启动时把地址改写成正式路径（`/results?paper=…`），不再有 `#`。`tools/check_site.py` 与 `vendor/` 一并移除。
- 信息架构：概览页做「理解、判断与追踪」（6 个读数、最新确认、方向进度含「问题 N」与正在做的人）；加入页做「拿 prompt 与领题」（复制参与 prompt、方向 `--topic` 列表、交了之后会怎样的 4 步、赏金榜与任务 prompt、给 AI 的边界）；用户页做「一个人的贡献轨迹」。
- Lean 命题页（`/lean`，导航第 4 项）：读 `data/lean.json`，4 个 KPI（形式化 / 已冻结待证 / 证明成立 / 确认有问题）+ 搜索 + 20 份/页；展开每份可见 claims、跳过的结论、prove/refute/misformal 的 issue 快捷入口与 Lean 文件链接。首页只留「Lean 命题 · 形式化与证明进度」入口，不再内嵌长列表。
- 用户页（`/user`，导航「我的」）：读 `data/activity.json`（按北京时间记的每日 Lean 分），`?u=` 直链、未指定时读 `localStorage['desk-me']`；个人资料 + 4 个读数 + 得分构成 + 53 周热力图（对数刻度、月份标签、自绘 tooltip）+ 手上正在领的论文 + 所有用户选择器。贡献榜里的名字都指到这里。
- 领取记录（贡献榜页）：活跃领取（claimed/check，含 24h 租约进度条）与已审完记录，首屏 5 条、抽屉搜索 + 20 条/页；数据只读 `claims.json`（标题来自 tasks/papers），不加载 `submissions.json`；区块接近视口才加载。
- 赏金榜（只在加入页）：按「历史线索优先、再按引用数」列可领论文，行尾「领题 prompt」给出该题专用 prompt，可一键复制；全部列表在抽屉里搜索、50 条/页。概览页读数面板只留一条「去加入页领题」入口，支持 `/join?section=bounty` 直落。
- 论文标题即原文入口：概览、问题页、审计结果、赏金榜与论文/领题抽屉里的标题点击在 arXiv 原文（新标签页）打开，可展开行内不会误触发展开；领取记录与用户页的标题进审计结果。审计结果行另有「报告」按钮打开抽屉，`?paper=` 深链不变。
- 贡献榜页：每行注明分数组成（来自 `data/lean_credits.json` 明细，逐项之和等于榜单总分；确认问题 25、笔误 3、证明 3、形式化 5）；区块头部「计分规则」按钮打开规则抽屉（分值表、赏金档位、笔误十分之一、AI4math 与早期贡献口径）；审计先驱者有大徽章、16 人卡片和贡献榜行内小徽章；「一起来做」7 张卡。
- 头像来自 GitHub（`github.com/<user>.png`），被阻断时回退 `wsrv.nl` 图片代理，再回退首字母；固定宽高避免布局跳动。
- 动效与手感：动效 token（120/160/220ms）、细滚动条、导航下划线、路由进入、抽屉开合与 1:1 跟手拖拽（顶部橡皮筋阻尼、可中断回弹）；`prefers-reduced-motion` 下全部降级。
- 截图自查：`node tools/shot.mjs --path community --out .impeccable/shots/x.png --width 1440 --height 1000 [--full] [--theme light] [--eval "js"]`（默认首页 `--path ''`，旧的 `--hash '#/…'` 仍兼容；先 `pnpm --dir web build`；脚本自带 `vite preview` 与无头 Chrome）。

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
| `formalise <arXiv 编号>`、`prove`/`refute A<n>.claim_k`、`appeal`/`misformal A<n>.claim_k` | **Lean 流程**（`.github/workflows/lean.yml`，规则见 [docs/LEAN_PROCESS.md](docs/LEAN_PROCESS.md)）：交 Lean 形式化（附带反例）→ 审计台 AI 审核冻结 → AI 盲写第二版并证明等价，CI 在断网沙箱里编译、内核核对目标和公理。人工 `review`、`equiv` 已取消。状态在 `data/lean.json` |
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

| 做什么 | 分 |
|---|---|
| 形式化一篇论文（至少一条命题被冻结；每人每篇一次），**按覆盖率给** | 5 × 覆盖率 |
| 你写的命题被**确认有问题**（Lean 反例，你附的或审计台 AI 找的 + AI 的第二版证明等价） | **25** |
| 同上，但自动关卡判为笔误（论文本意成立，只是符号、下标、常数写错） | 3 |
| 你写的命题被 Lean 证明成立 | 3 |
| 指出形式化写错了（`misformal`），被采纳 | 5 |

- **知名论文全部 × 赏金**：论文引用 ≥100 次 ×3，≥50 次 ×2，其余 ×1。这篇论文上得的每一项分都乘。
- **一个人走完一篇**：领取、写成 Lean、附上反例、提交一次。问题确认后得 5 + 25 = 30 分，知名论文 60 或 90 分。
- 审核、第二版、等价、定性都由审计台 AI 做，不计分。问题确认之前不发分，免得误报；AI 换模型重试几轮仍证不出等价的，停在「未确认」，不计分。
- 每篇论文每人只算分最高的一条确认问题。
- 规则在 `tools/ci.py` 的 `LEAN_POINTS`，每小时按 `data/lean.json` 全量重算，改了规则所有人一起重算。

所有人一视同仁，总分只算按现在流程得的 Lean 分（`data/lean_credits.json` 里 `source: desk` 的行，机器人按 `data/lean.json` 全量重算）。审计台 Lean 流程上线前，维护者用内部流水线审过的 111 篇（`source: AI4math` 的行）明细保留，只作「早期贡献」荣誉记录，不计分；这些论文想拿分，要按现在的流程重新走一遍：形式化（附带证伪），其余由审计台 AI 完成。

复跑时还会拦空跑：pass 或 fail 的脚本如果除了 print 之外没有任何变量、函数或运算（比如照抄模板的 `print('CHECK pass ...')`），按复跑不一致退回。

整套状态可以随时用 `python3 tools/ci.py refresh` 从提交重算，每小时的定时任务也会重算一次。

## 许可

Apache-2.0。版式参考 goldbach-proofs，见 [NOTICE](NOTICE)。