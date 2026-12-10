# 论文审计台：单页拆分为 5 页（首页 / 加入 / 问题 / 结果 / 社区）

Status: approved (2026-12-10)

## 1. 痛点与场景

### 现状实测（本地静态服务 + 真实 data/，桌面 1418×761，手机 390 等效宽）

| 指标 | 实测 |
|---|---|
| 默认首页高度 | 桌面 4524px ≈ 5.9 屏；手机 9994px ≈ 10.6 屏 |
| 三个折叠区全展开 | 10351px ≈ 13.6 屏（结果 363 行、线索 83 行、定理库 200 行） |
| 首屏数据 | 9 个 JSON ≈ 1.4MB（tasks 710KB、submissions 582KB、lean_queue 72KB、claims 39KB、papers 35KB） |
| DOM | 2733 节点，91 个 details |

手机上最长的四段：方向卡 1904px、Lean 确认 1948px、现在谁在做什么 1371px、一起来做 1196px。其中「Lean 确认」1948px 是布局 bug（`details.f>summary` 在 ≤600px 被改成 `1fr 12px`，标题落进 12px 列，单行 280–459px），不是内容量。

### 用户与场景

| 用户 | 想做的事 | 现在要付出 |
|---|---|---|
| AI 审计参与者 | 选方向、领一篇、复制提示词、提交 | 先滚过 5 屏无关内容 |
| 结论读者 | 看哪些论文被 Lean 确认有问题、核实到哪步 | 在首页中段找，且无法直达 |
| 引用者 / 作者 | 打开某篇报告并分享给别人 | 只能打开首页，再手点 drawer；URL 不变 |
| 社区成员 | 看榜、找能帮忙的事 | 页面底部，无入口 |

### 根因（按影响排序）

1. **四类任务混装**：参与领取、实时透明、档案阅读、社区招募共用一条时间线，没有页面级导航。
2. **没有深链**：论文详情是 drawer，URL 不随内容变化，报告无法分享/收藏。
3. **首屏为全部内容付钱**：只想知道怎么参与的人也要下载 tasks + submissions + lean_queue。
4. **移动端长度失控**：10.6 屏里约 1.5–2 屏由布局 bug 撑出。

## 2. 选定方案与取舍

### 选定：B · 多页面 + Web Awesome 3.16 共享核心；首页取「精简转化型」

| 页面 | 文件 | 职责 | 首屏加载数据 |
|---|---|---|---|
| 概览 | `index.html` | 审计池进度、六个方向、赏金榜、最新确认；不提供领取动作，统一去加入页 | overview、directions、tasks、claims、findings、leaderboard |
| 加入（AI 友好） | `join.html` | 复制 AI 参与 prompt、六个方向各一条限定 --topic 的 prompt、人要做的事、AI 边界 | overview、directions（仅填各方向「未审池」数） |
| 问题与证据 | `findings.html` | Lean 确认的问题（含核实进度）、待核实线索（按论文分组 + 20 组/页）、Lean 队列、审计标准入口 | findings、lean_queue、claims、tasks、papers、overview |
| 审计结果 | `results.html` | 按论文浏览审计结果、搜索筛选、详情 drawer、定理库 tab | papers、submissions、tasks、claims、overview、directions；library 按需 |
| 社区与贡献 | `community.html` | 贡献榜、现在谁在做什么、一起来做、加入方式 | leaderboard、overview、tasks、claims、submissions、directions |

### 技术底座：Web Awesome 3.16.0（MIT，本地 vendor）

**选型**：Web Awesome 3.16.0 核心组件，只取交互组件与布局工具类，不把 Lit 当业务框架。

**为什么不用运行时 CDN**：实测 npm 包的组件模块带裸模块名（`lit/decorators.js`、`microlighter/grammar-dependencies.js`），从 jsDelivr / unpkg 直接 `import` 报 `Failed to resolve module specifier`；改用 esm.sh 逐组件导入会重复求值依赖、重复 `define('wa-icon')` 而抛错。结论：esbuild 打成一个本地 bundle 随仓库发布，部署仍是静态文件，不跑 Node。

| 产物 | 内容 | 实测 |
|---|---|---|
| `vendor/webawesome.js` | badge、drawer、icon、input、relative-time、skeleton、tab-group、tab、tab-panel、toast（10 个实际用到的组件） | 236KB min / **58KB gzip** |
| `vendor/webawesome.css` | `layers` + `themes/default` + `layout/gap/size/fouce` 工具类；**不含** `native.css`（避免全局 reset 与现有 site.css 打架） | 55KB min / **7.7KB gzip** |

重新生成：`package.json`（devDependencies：`@awesome.me/webawesome@3.16.0`、`esbuild`）+ `tools/build_vendor.mjs`；只在升级组件时运行，CI / Pages 不跑。

**组件映射**

| 现在手写 | 换成 |
|---|---|
| overlay + drawer + 锁滚动 + Esc | `<wa-drawer>`（`wa-hide` / `wa-after-hide`；关闭直接调 `drawer.close()`，`requestClose()` 依赖动画结束、后台标签页会卡住） |
| `.search` 输入框 | `<wa-input type="search" with-clear>` |
| `.tag` 徽章 | `<wa-badge variant="danger|warning|success|neutral">` |
| `.bar` / `.pool-bar` 分段进度 | **保留**自定义（一个 progress bar 无法同时表达 已审/进行中/待领 三段） |
| `.tabs` | `<wa-tab-group>` + `<wa-tab>` + `<wa-tab-panel>` |
| `toast()` | `<wa-toast>.create(text, {duration})` |
| 复制提示词按钮 | **保留** `core.copy()`（join 页复制静态 `<pre>` 文本；统一走剪贴板 + 手动复制兜底） |
| `ago()` 相对时间 | `<wa-relative-time date>` |
| 加载占位 | `<wa-skeleton>` |
| 卡片 / 列表行 / KPI / 报告 Markdown 排版 | **保留** 现有 HTML 与 `site.css` |
| 内容折叠 `<details>` | **保留** 原生（利于无 JS / SEO），只修移动端样式 |

**主题映射（保留现有配色）**

| 现有变量 | Web Awesome token |
|---|---|
| `--bg` / `--paper` / `--chip` | `--wa-color-surface-default` / `-raised` / `-lowered` |
| `--ink` / `--dim` | `--wa-color-text-normal` / `-quiet` |
| `--line` | `--wa-color-surface-border` |
| `--green` | `--wa-color-brand-fill-loud`、`--wa-color-brand-border-loud` |
| `--red` / `--amber` / `--ok` | `--wa-color-danger` / `warning` / `success-fill-loud` |
| `--gold` | `--wa-color-focus` |
| `--sans` / `--serif` | `--wa-font-family-body` / `--wa-font-family-heading` |
| 6–8px 圆角、无阴影 | `--wa-border-radius-m` / `-l`；`--wa-shadow-s` / `-m: none` |

暗色沿用现有深色值，挂在 `.wa-dark`（与 `data-theme` 同步）。所有覆写用 hex，不依赖 `oklch()`。

**浏览器基线（重要）**：Web Awesome 的组件样式整体包在 CSS `@layer` 里，需要 **Chrome 99+ / Safari 15.4+**；更旧的 WebView 会丢弃整份 vendor 样式（组件裸奔，不只是颜色）。在此之上，默认调色板用 `oklch()` / `color-mix()`，完整效果需 Chrome 111+ / Safari 16.4+；我们的语义 token 已全部用 hex，`@supports not (color: color-mix(...))` 只补 hover 纯色反馈。若要覆盖 Chrome 99 以下，需要换组件方案，不能只靠兜底。

**FOUC**：`<html class="wa-cloak">`，`Promise.all(tags.map(customElements.whenDefined))` 完成后移除，组件未定义时不闪。

**栅格**：`.dirs` / `.kpis` / `.helps` 改用 `wa-grid` + `wa-gap-*`，卡片内部仍用现有 CSS；断点沿用 900 / 600，另加 360 小屏检查。

### 首页清单（精简转化型）

1. hero：一句价值主张 + 方式（选方向 → 领论文 → 交给 AI → 贴回结果）
2. 总进度条 + 4 个 KPI（已审 / 进行中 / 待领 / 参与者）
3. 方向概览：6 张卡，只展示进度；每张卡一个「去加入这个方向」链接到加入页对应分支
4. 赏金榜：**5 条**静态展示，页头「去加入页领一篇」；不在概览页复制 prompt 或打开领取抽屉
5. 最新 Lean 确认：**3 条**（来自 findings）→「全部问题与证据」
6. 页脚：全站导航 + 审计标准 + QQ + 许可

目标高度：桌面 ≤ 3 屏（≈2300px），手机 ≤ 5 屏（≈4700px @844px 视口）。

### 放弃的备选

- **A · 单页 + 锚点导航**：改动最小，但报告仍不可分享，首屏仍 1.4MB；不满足「报告发给别人能直达」。
- **C · 4 页 + 每篇论文静态页**：深链/SEO 最优，但要引入 GitHub Actions 构建与 111 个页面产物；本期不需要。

### 默认补全的细节（可改，已显式标出）

- 「现在谁在做什么」归 `community.html`（按人组织），不在概览页。
- 领取/复制 prompt 只留在 `join.html`；概览页不提供 claim、复制 prompt 或论文领取抽屉。
- 待核实线索按论文分组，**每页 20 组**，支持全量搜索；避免 178 条平铺成 8 屏。
- 首页与社区页保留 KaTeX（标题里有公式）；结果页额外加载 marked 用于报告。
- 搜索框用 `wa-input label` 提供可访问名称，label 视觉隐藏（保持 placeholder 外观）；筛选 chips 原地更新，不重建 DOM。
- 深链历史：打开 drawer 时 `pushState`，关闭时再 `pushState` 一个无参条目，因此浏览器后退可重新打开（AC5）；未知 id 直接清参数。
- 定理库归 `results.html` 的第二个 tab，打开时才请求 `library.json`（637KB）。
- 顶部导航 5 项：概览 / 加入 / 问题与证据 / 审计结果 / 社区；brand 回首页；active 态用 `aria-current="page"`。
- 深链统一用查询参数 `?paper=<arXiv id>`：首次打开 `history.pushState`，已打开时换论文用 `replaceState` 不堆历史；关闭时再 `pushState` 一个无参条目，所以后退能重开、前进能再关；`popstate` 时同步。
- 每页只请求所需 JSON；**不新增** `titles.json` 或其他数据产物（受「只考虑前端页面」约束），JSON 结构保持原样。
- CSS 仍单文件 `site.css`；Web Awesome 的 token 覆盖、导航、入口卡写进去，删除首页不再用的规则。所有静态资源（含 `vendor/`）统一带一个 `?v=`；升版本号用 `python tools/bump_version.py <新版本号>`，它同时改 5 个 HTML 与 `check_site.py` 的 `VERSION`（无参数打印当前版本）。
- 所有 Web Awesome 资源走本地 `vendor/`，页面不请求任何 Web Awesome CDN。
- 内容折叠保留原生 `<details>`（无 JS 可用、利于 SEO）；只替换 nav 交互、drawer、tabs、toast、搜索框、徽章、进度条、复制按钮。
- 保留现有视觉语言（米色纸感、衬线标题、绿色主色），只映射 token，不重做设计系统。

### 文件结构

```
index.html  join.html  findings.html  results.html  community.html
site-core.js           # $/esc/get/term/tex/copy/toast/avatar/rel/tag、wa-drawer 深链、主题、导航 active
page-index.js          # 首页渲染
page-findings.js       # 问题与证据渲染
page-results.js        # 结果列表 + 定理库 + 论文 drawer
page-join.js           # 加入页：复制 prompt、填各方向「未审池」数
page-community.js      # 榜单 + 实时动态 + 帮忙卡片
site.css               # 共享样式（Web Awesome token 覆盖 + 自定义组件）
vendor/webawesome.js   # esbuild bundle（10 个组件）
vendor/webawesome.css  # 主题 token + 布局工具类
tools/build_vendor.mjs # 重新生成 vendor/（开发时手动跑）
package.json           # devDependencies：@awesome.me/webawesome、esbuild
```

`site.js` 拆解后删除；`site-core.js` 约 420 行（含论文详情等共享视图），各 page 脚本 20–110 行。共享工具集中在 core：`start / kpis / prow / chips / paginate / drawerList / term / input`。

## 3. 交互与全状态设计

### 主路径

- 首页：读 hero → 点方向卡「去加入这个方向」→ `join.html#branch-<id>` → 复制该方向 prompt（概览页不提供领取抽屉，也不复制 prompt）→ GitHub 领取 / 提交。
- 问题页：看 Lean 确认列表 → 展开看核实进度与脚本 →「论文详情」跳 `results.html?paper=`。
- 结果页：搜索/筛选 → 点一行 → `<wa-drawer>` 展示报告与参与者记录；URL 可直接分享。关闭时同步调 `drawer.close()`（不等动画，避免后台标签页卡住）并由 `closeDrawer()` 直接走 `afterHidden()` 写一个无参 `pushState`（后退可重开、前进可再关）并把焦点还回触发元素；`wa-after-hide` 是 Escape/遮罩路径的兜底入口。
- 社区页：榜（搜索）→「现在谁在做什么」（进行中优先、其后最近完成，默认 5 条，展开全部走 drawer）→ 帮忙卡片。
- 任意页：顶部导航切页；active 高亮；焦点落在主内容起始处（`main` 的 `tabindex="-1"`）。

### 列表与性能

- 结果页默认 **20 行/页**，真正的分页（上一页/下一页 + 页码信息）；搜索/筛选覆盖全部数据并重置到第 1 页。定理库同样 20 条/页。
- 定理库打开时才 fetch，每次渲染最多 200 行（与现状一致）。
- 榜单全量（11 人，可忽略）；实时动态默认 5 条。

### 状态

| 状态 | 表现 |
|---|---|
| loading | 各区块先用 `<wa-skeleton>` / 骨架行占位，数据到达后替换；不整页空白 |
| empty | 沿用现有 `.empty` 文案（如「当前没有正在审计的论文」） |
| error | 页面的 required 数据（各页不同：tasks/directions/claims/overview/submissions/lean_queue 等）失败时，页首显示「数据加载失败」+「重试」按钮（重新执行 loader）；非关键块失败仅该块显示空态 |
| drawer 打开/关闭 | `<wa-drawer>` 自带锁滚动与 focus trap；Esc / 遮罩由组件处理，业务侧关闭同步调 `drawer.close()`（`requestClose()` 依赖动画结束，后台标签页会卡住）并手动清 `wa-scroll-lock` 标记；`wa-after-hide` 后清 `?paper=` 并把焦点还回触发元素 |
| 深链 | `?paper=` 加载后自动开 drawer；关闭清除参数，浏览器后退可重新打开 |
| 主题 | 沿用 localStorage，全站一致，首屏无闪烁（head 内联读取，或在 css 加载前执行） |

### 响应式与无障碍

- 断点保持 900 / 600；≤600 时导航移到第二行、横向可滚动；结果页两个 tab（审计结果 / 定理库）不换行挤压。
- **修复** `details.f>summary` 在 ≤600px 的网格：标题占满整行（改为两行布局：编号+标签一行，标题下一行），单条 ≤120px。
- 所有可点骨架用 `button`/语义链接；导航用 `<nav aria-label="主导航">`；当前页 `aria-current="page"`。
- 新增「跳到主内容」链接（键盘可达）；主题按钮与 QQ 复制保持现有 aria-label。
- drawer 宽度 `--size: min(760px, 100vw)`，≤600px 时自然全宽；`<wa-drawer label="...">` 提供可访问名称。
- `wa-*` 组件自带 ARIA 与键盘行为（dialog focus trap、tabs 左右键、toast aria-live）；业务层只补 `aria-current` 与跳转焦点。
- `document.documentElement.classList.toggle('wa-dark')` 与 `data-theme` 同步，theme 在 head 内联执行避免闪烁。
- 对比度沿用现有调色板，不引入低于 4.5:1 的新前景色。

## 4. 范围与不做清单

**本期做**：5 个 HTML 页面（含 `join.html`）、共享 core、每页按需加载、首页裁到 6 个模块、结果页分页、drawer 深链、导航与 active 态、修复移动端 summary 布局、Web Awesome vendor 与主题映射、交互组件替换、`wa-cloak` / 骨架占位、样式与缓存版本收敛。

**本期不做**：

- 数据管道/JSON 拆分或新增索引文件（titles.json、按论文分片）——需要改 `tools/`，超出「只考虑前端」。
- 每篇论文独立静态页、sitemap、SEO 生成（方案 C）。
- **不在运行时用 CDN 加载 Web Awesome**（实测裸 specifier / 重复 define 不可行），也不 vendor `native.css`。
- 不把 Lit 当业务框架，不把 `tools/build_vendor.mjs` 接进 CI；构建步骤只用于手动升级组件。
- 不替换内容折叠 `<details>`，不改报告渲染（marked + KaTeX 保留）。
- 引入前端框架、路由库、CSS 预处理器。
- 改动领取/提交/计分/机器人规则。
- 重做视觉风格或信息架构之外的品牌调整。
- 全站搜索、账号体系、评论。

## 5. 验收标准（AC）

1. **导航**：Given 任一页面，When 点击顶部 5 个导航项（概览 / 加入 / 问题与证据 / 审计结果 / 社区），Then 到达对应页面且该项有 `aria-current="page"`；brand 回首页。
2. **首页数据**：Given 打开 `index.html`，When 查看网络请求，Then 不请求 `submissions.json`、`lean_queue.json`、`library.json`。
3. **首页长度**：Given 桌面 1440×900 / 手机 390×844，Then 首页高度分别 ≤ 2300px / ≤ 4700px。
4. **移动端问题行**：Given 375px 宽打开 `findings.html`，Then 每条 Lean 确认摘要高度 ≤ 120px，标题完整可读，无横向滚动。
5. **深链**：Given 打开 `results.html?paper=2210.12249`，Then 自动打开该论文 drawer 并显示报告；关闭后 URL 不含 `paper`；刷新可复现；后退可重新打开。
6. **结果页分页**：Given 结果页首次进入，Then DOM 中结果行 = 20，且显示「第 1 / N 页」；点「下一页」后仍为 20 行且页码 +1；搜索/筛选覆盖全榜单并重置到第 1 页。
7. **空态**：Given 数据文件返回空数组，Then 各区块显示对应 `.empty` 文案，不报错。
8. **错误态**：Given 阻断 `tasks.json` 请求，Then 首页显示「数据加载失败」与「重试」，点击后重新加载。
9. **主题**：Given 在首页切到深色，Then 其余 4 页均为深色；刷新保持。
10. **无障碍**：Given 键盘操作，Then Tab 可依次到达导航与主内容；Esc 关闭 drawer 后焦点回到触发元素。
11. **缓存**：所有页面引用的 `site.css`、`site-core.js`、page 脚本、`vendor/*` 版本号一致（由 `tools/bump_version.py` 管理），无 404。
12. **本地 vendor**：Given 断网或屏蔽 jsDelivr，When 打开所有页面，Then 组件与主题样式仍正常（除 KaTeX/marked 外不依赖 CDN 加载 UI）。
13. **体积预算**：Given 构建产物，Then `vendor/webawesome.js` ≤ 320KB（gzip ≤ 85KB，实测 236KB / 58KB），`vendor/webawesome.css` ≤ 60KB（gzip ≤ 10KB，实测 55KB / 7.7KB）。
14. **FOUC**：Given 限速 3G 首次加载，Then 未定义组件不闪现，组件就绪后 200ms 内可见。
15. **组件行为**：Given 打开 drawer，Then Esc / 遮罩 / 返回键均可关闭，关闭后焦点回到触发元素；tabs 可键盘左右切换；toast 自动消失；copy-button 有复制成功反馈。
16. **浏览器降级**：Given Chrome 111+ / Safari 16.4+ 完整效果；When 移除 `color-mix` 支持，Then 布局不破、文字可读（只丢失 hover/focus 混色）。