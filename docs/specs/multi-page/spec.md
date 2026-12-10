# 论文审计台多页重构：技术规格

Status: approved (2026-12-10)

## 1. 目标与边界

交付：`index.html` / `join.html` / `findings.html` / `results.html` / `community.html` 五个静态页；共享 `site-core.js`；Web Awesome 3.16 本地 vendor 与主题层；`?paper=` 深链；移动端 `details.f>summary` 修复；旧 WebView 纯色兜底。

不做：数据管道/JSON 结构改动、每篇论文静态页/SEO 生成、后端与机器人、账号、全站搜索、运行时 Web Awesome CDN、CI 中跑 Node 构建。

## 2. 开源选型结论

| 候选 | 能力 | 活跃度/协议 | 体积（实测） | 结论 |
|---|---|---|---|---|
| Web Awesome 3.16 | 70 个 Web Components，含 drawer/tabs/toast/input/badge | 2026 活跃，MIT 核心 | 10 个实际用到组件 236KB / 58KB gzip | **采用**，本地 vendor |
| Bootstrap 5.3.8 | 组件全，无构建 | 成熟，MIT | CSS 232KB + JS 80KB | 备选；默认外观与纸感冲突更大 |
| Shoelace 2 | Web Components | 已停止（2.20.1） | — | 不采用 |
| Element Plus | 后台组件 | 活跃，MIT | ~300KB gzip + Vue | 不采用（审美/框架约束） |
| esbuild 0.28 | ESM/CSS 打包 | 活跃，MIT | devDependency | **采用**，仅生成 vendor |
| marked 12 / KaTeX 0.16 | Markdown/公式 | 现有依赖 | 现有 | **复用**，不改 |

安全：只装 `@awesome.me/webawesome` 官方 scope；Web Awesome 无 postinstall；esbuild 的 postinstall 只装平台二进制。vendor 产物入库，运行时不依赖 npm。

## 3. 模块依赖表与共享文件

功能需求：FR-1 页面骨架/导航/主题；FR-2 首页；FR-3 问题与证据；FR-4 结果与定理库/深链；FR-5 社区；FR-6 vendor 与设计 token；FR-7 响应式与移动端修复。

设计模块与独占文件：

| DP | 独占文件 |
|---|---|
| DP-1 vendor/theme | `vendor/webawesome.js`、`vendor/webawesome.css`、`tools/build_vendor.mjs`、`package.json`、`site.css` |
| DP-2 core | `site-core.js` |
| DP-3 home | `index.html`、`page-index.js` |
| DP-4 findings | `findings.html`、`page-findings.js` |
| DP-5 results | `results.html`、`page-results.js` |
| DP-6 community | `community.html`、`page-community.js` |
| DP-7 join | `join.html`、`page-join.js` |

依赖表（行 FR，列 DP；X 表示影响，0 表示不影响）。下表是 2026-12-10 最初 4 页版本的矩阵；DP-7 join 是之后追加的，只依赖 DP-1/DP-2，未回填这张表：

| FR \ DP | DP-1 | DP-2 | DP-3 | DP-4 | DP-5 | DP-6 |
|---|---|---|---|---|---|---|
| FR-1 骨架/导航 | X | X | 0 | 0 | 0 | 0 |
| FR-2 首页 | 0 | X | X | 0 | 0 | 0 |
| FR-3 问题页 | 0 | X | 0 | X | 0 | 0 |
| FR-4 结果页 | 0 | X | 0 | 0 | X | 0 |
| FR-5 社区 | 0 | X | 0 | 0 | 0 | X |
| FR-6 vendor/token | X | 0 | 0 | 0 | 0 | 0 |
| FR-7 响应式修复 | X | 0 | 0 | X | X | X |

右上角为 0，可先锁定 DP-1/DP-2 接口，再并行 DP-3..6。

共享文件（不可并行修改）：`site.css`、`site-core.js`、5 份导航/页脚标记、`?v=` 版本号、`package.json`。

推荐顺序：DP-1 → DP-2 → DP-3/4/5/6 → FR-7 回归。

## 4. 核心接口与异常边界

全局命名空间 `window.DESK`（经典脚本，避免业务代码 ESM 化）：

```js
DESK.start(names, required, render)  // mount + load + updated + setContext + render（渲染异常进 errorbar）
DESK.load(names)            // Promise<Record<string, any|null>>，单文件失败返回 null，不 reject
DESK.ctx                    // { overview, directions, tasks, papers, claims, subs, findings, lean, board, titles, topics, dirs }
DESK.mount()                // 主题、导航 active、drawer 事件绑定、点击委托（start 内调用）
DESK.openDrawer(title, html) / DESK.closeDrawer(byPop?)
DESK.openPaper(id, {updateUrl})   // 有 subs 才渲染参与者记录；未知 id 显示“找不到”并清 URL
DESK.deepLink()             // results 页：?paper=、pushState/popstate
DESK.toast(text)            // wa-toast.create(text, {duration:2400})，异步失败走 fallback
DESK.copy(text, msg)
DESK.tex(el) / DESK.term(v) / DESK.input(el, fn, wait)
DESK.kpis / DESK.prow / DESK.chips / DESK.paginate / DESK.drawerList
DESK.isOpen(id) / DESK.isDoing(id)
DESK.esc / DESK.avatar / DESK.rel / DESK.tag / DESK.bountyOf / DESK.links / DESK.subsBlock
DESK.topicOf / DESK.setPaperParam / DESK.fail
```

页面脚本约定：`<body data-page="index|join|findings|results|community">`，每页 IIFE 只调用 `DESK.start` 并在回调里渲染。

异常规则：数据失败 → 页首错误条 + 重试（移除骨架）；报告 404 → “暂无报告”；clipboard 失败 → 手动复制 drawer；深链 id 不存在 → drawer 显示“找不到这篇论文”并清 URL；定理库失败/15s 超时 → 空态 + 重试。

## 5. 测试入口与验证命令

```bash
python3 -m http.server 8765   # 打开 http://127.0.0.1:8765/index.html
python3 tools/check_site.py   # 静态链接/资源/版本号/无运行时 CDN/跨页锚点/join 分支 h3 与 --topic 一致/SRI 检查
python3 tools/bump_version.py # 打印当前版本；带参数则统一改 5 个 HTML 的 ?v= 与 check_site.py 的 VERSION
node tools/smoke_frontend.mjs # 前端冒烟测试（Node 22+，需本机 Chrome/Edge；或 pnpm test:frontend）
```

人工验证矩阵：AC 1–16（design.md），重点：首页两次视口高度、findings 375px 行高、`?paper=` 关闭→后退→前进、结果页 20 行/页分页与全榜单搜索、断网 vendor、深色主题。旧 WebView 注意：不支持 CSS `@layer`（Chrome <99）会整份丢弃 vendor 样式，`@supports` 只兜住 color-mix，不能视为已兼容。

## 6. 实现记录与偏差（2026-12-10）

- 实测：首页桌面 1847px / 手机 3787px（2.1 / 4.5 屏）；findings 手机 2414px（2.9 屏），确认条目 70px、线索条目 ≤120px；结果页桌面约 20 行/页；社区 2325px。
- 首页「查看全部赏金」改为抽屉列全部待领，不跳结果页（结果页是已审档案）。
- 待核实线索按论文分组，每页 20 组并支持搜索，避免 178 条平铺。
- 列表分页统一为 `DESK.paginate`：结果页 20 行/页、定理库 20 条/页、findings 线索 20 组/页、抽屉列表 20 条/页；搜索/筛选覆盖全量并重置到第 1 页。
- 多段进度条与复制提示词保留自定义：前者单一 progress bar 表达不了三段，后者复制 join 页静态 prompt 并带手动复制兜底。
- 结果页额外加载 `directions.json`（1KB）用于返回方向链接；首页/社区保留 KaTeX 渲染标题公式。
- `vendor/webawesome.js` 只打实际用到的 10 个组件：236KB min / 58KB gzip；`vendor/webawesome.css` 55KB / 7.7KB gzip。
- 2026-12-10 追加：加入页 prompt 固定使用公开站点地址（`https://lizaixi01.github.io/paper-audit-desk/`），不随本地 origin 改写；本地预览复制到的也是线上地址。
- 2026-12-10 追加：所有列表统一分页（默认 20/页，上一页/下一页），搜索覆盖全量并回到第 1 页；贡献榜默认前 5 名，查看全部用抽屉。
- 2026-12-10 追加：贡献榜默认显示前 5 名，页头「查看全部 N 人」用抽屉展示全部（带搜索、分页）；分数构成悬停/focus 展开。drawer 关闭改为同步关 `drawer.close()`，避免后台动画卡住和快速重开被旧关闭覆盖。
- 2026-12-10 追加：首页改为「概览」（进度/方向/赏金榜/最新确认），不再提供领取与复制 prompt；领取动作统一在 `join.html`。方向卡链接到 `join.html#branch-<id>`。（本条已被下文 2026-12-10 追加「赏金榜行尾领题 prompt」部分覆盖：赏金榜恢复领取入口，其余不变。）
- 2026-12-10 追加：新增 `join.html`（AI 友好的加入页，顶部复制通用 prompt，六个方向各一条 `--topic` prompt）；`join-zh.txt` 加 UTF-8 BOM 修复 `text/plain` 无 charset 时的乱码；导航改为 5 项，prompt 统一指向 `join.html`。
- 2026-12-10 review 后修复：AC5 改为 pushState/popstate（实测关闭→后退重开→前进关闭）；搜索框改用 `label` 并视觉隐藏；chips 原地更新保留键盘焦点；定理库 loading/error/retry 状态机；未知深链清 URL；drawer 在后台标签页的关闭动画不结束时用 `drawer.close()` 兜底。
- 去重：`start / kpis / prow / chips / paginate / drawerList / term / input / isOpen / isDoing` 收进 core；页面脚本净减约 27 行，core 因上述修复净增，整体行数略增但重复逻辑已收敛。CSS 删除重复 token 映射、死规则和 no-op `@supports` 约 30 行；`vendor/**`、`pnpm-lock.yaml` 标记为 generated，降低 review 噪声。
- 2026-12-10 第二轮 review 后修复：5 个 `<wa-drawer>` 补 `light-dismiss`（遮罩可关闭，AC15）；社区页补 `directions.json`，行内不再是空方向段；结果页 drawer 改为只读（报告/提交记录 + 去加入页，领取与复制 prompt 仅留 join）；join 改走 `DESK.start`；`claims / submissions / tasks / overview` 按页面依赖纳入 required；分页与 drawer 每次重写内容后统一重跑 KaTeX；报告 HTML 增加 URL scheme 与事件属性消毒；方向卡「已审/待领」与总进度口径统一（计入 `claims.done`），join 的方向数字改称「未审池」；锚点补 sticky 偏移并让 findings 深链滚动到目标；定理库中不存在的论文不再出按钮；`check_site.py` 增 CSS 括号与方向锚点检查。第三轮已补：CDN SRI、KaTeX CSS 非阻塞、`vendor/` 引入 scroll-lock 样式、`node tools/smoke_frontend.mjs` 冒烟测试。仍未处理：Google Fonts 不支持 SRI；冒烟测试未接 CI/未覆盖移动端与完整 AC；`bump_version.py` 不校验资源内容指纹。
- 2026-12-10 第三轮文档校正（按当前实现）：交付 5 个页面、导航 5 项（概览 / 加入 / 问题与证据 / 审计结果 / 社区）；列表分页统一是 `DESK.paginate`（结果 20 行/页、定理库 20 条/页、findings 线索 20 组/页、抽屉 20 条/页）；`DESK.promptFor` 已随概览页领取入口移除而删除，复制/领取只在 `join.html`（该条已被下文「赏金榜行尾领题 prompt」部分覆盖，现由 `DESK.claimPrompt`/`DESK.openClaim` 承担赏金榜一侧）；drawer 宽度是 `--size: min(760px, 100vw)`；关闭 drawer 与打开一样写 `pushState`（`setPaperParam(null, true)`），因此后退可重开、前进可再关；join 方向数字的口径是「未审池」（`directions.open`），不是待领。新增 `tools/bump_version.py`（仅标准库、原子写、幂等：同时改 5 个 HTML 的 `?v=NN` 与 `check_site.py` 的 `VERSION`，无参数打印当前版本）；`check_site.py` 增加 join 分支 article 的 h3 名称与 `--topic <id>` 校验，旧检查全部保留。
- 2026-12-10 追加（维护者要求，覆盖本节「概览不再提供领取」的那一条）：首页赏金榜每行行尾加「领题 prompt」按钮，点开抽屉给出这一题专用的形式化 prompt（`DESK.claimPrompt` / `DESK.openClaim`：arXiv 链接、赏金与引用数、`desk.py claim/formalise` 命令、`prompt/lean-zh.md` 链接），可一键复制；结果页抽屉仍只读，领取入口只在赏金榜与 `join.html`。同轮把列表行的列宽收进 `--prow-*` 变量、徽标列由固定 110px 改成 `minmax(160px,max-content)`（原来「历史线索 · 待 Lean 形式化」会被裁掉两侧文字），`DESK.prow` 统一输出「编号 / 标题 / 引用数 / 徽标 /（可选）行尾操作」五个格子并给截断标题补 `title`，`[data-copy]` 代理从 `page-join.js` 移进 core 供所有页面共用；`.prow` 里的 `wa-badge::part(base)` 允许换行作兜底（列宽已按内容扩张，正常不触发；其它位置的徽标不受影响，避免被 flex 挤成竖排），行尾按钮所在行在 ≤820px 提前折行（≤600px 与其它行一致折两列）。行尾按钮带 `aria-label`（含论文编号与标题）与 `aria-haspopup="dialog"`，prompt 的 `pre` 可聚焦（`tabindex="0" role="region"`），键盘可读可滚。新增冒烟断言 A7/A8/A9/A10/B9/F4（徽标按字宽不裁字且单行、赏金榜每行按钮、领题 prompt 含该题 claim/formalise 命令、抽屉复制指向 prompt 本体、join 7 个复制按钮都能解析到目标），`check_site.py` 增加 `data-copy="#id"` 目标存在性静态校验。领题 prompt 的提交步骤与 `join-zh.txt` 的新流程对齐（`lean-check` → `formalise … --wait` → `status <issue>`）。
- 2026-12-10 产品转为只收 Lean（合并远端 main）：Python 审计提交停收，新增 `data/lean.json`、`docs/LEAN_PROCESS.md`、`prompt/lean-zh.md`、`data/badges.json` 与审计先驱者徽章。多页前端已适配：join 页改为 Lean 形式化 prompt（只写命题、本地编译、`formalise` 提交），概览新增 Lean 命题区与先驱者 KPI，社区新增「审计先驱者」与历史领取记录，贡献榜只算 Lean 分（Python 时期工作权重 0，仅以先驱者徽章记录），findings/results 的 Python 线索标注为历史并显示「待 Lean 形式化」。§1–§5 中关于 Python 审计流程的描述是改造前口径，当前行为以本节、`join-zh.txt` 与 `docs/LEAN_PROCESS.md` 为准。
