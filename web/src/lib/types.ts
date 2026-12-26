export type Num = number | string | null | undefined
export type Bool = boolean | string | null | undefined

/** 首页读数，由 tools/lean_desk.py overview() 每次同步时算好（口径见 lib/stats.ts）。 */
export interface Overview {
  updated?: string
  /** 已审论文：至少一条人写的 Lean 命题审核通过。 */
  audited?: string[]
  /** 已有正式归属，但还没有命题通过审核。旧版概览无此字段。 */
  owned_unreviewed?: Record<string, string>
  /** 审核通过的人写命题条数。 */
  statements?: Num
  /** Lean 确认有问题、能进展示厅的论文。 */
  confirmed?: string[]
  confirmed_claims?: Num
  /** 找到问题的论文（不含笔误）和它走到哪一步：published 已公示、pending 等自动关卡（旧数据可能有 publishing，按已公示算）。 */
  /** pilot：物理与工程试点的论文，问题页照常列出，首页「找到问题」不算（docs/DOI_PAPERS.md）。 */
  found?: Array<{ paper: string; stage: 'published' | 'pending' | string; pilot?: boolean }>
  /** 只有笔误或轻微问题（不影响主定理）的论文篇数。 */
  misprints?: Num
  open_tasks?: Num
  /** 数据版本：2 起带 stages / problems。 */
  schema?: Num
  /** 问题论文按阶段的篇数，后端算好，页面直接显示：published 已公示（含早期结果）、pending 等自动关卡、early 早期结果、total。 */
  stages?: { published?: Num; pending?: Num; early?: Num; total?: Num }
  /** 有问题的论文：found 加早期结果。 */
  problems?: string[]
  /** 问题页四块各列哪些论文（按显示顺序），后端分好：已公示、早期结果、只有笔误或轻微问题、复核中。 */
  sections?: { published?: string[]; early?: string[]; misprints?: string[]; reviewing?: string[] }
}

export interface Direction {
  id: string
  name?: string
  desc?: string
  color?: string
  audited?: Num
  open?: Num
  issues?: Num
  pending?: Num
}

export interface Task {
  id: string
  title?: string
  year?: Num
  field?: string
  topic?: string
  citations?: Num
  citations_checked?: Bool
  /** 后端 tools/venue.py 查的：true = OpenAlex、Semantic Scholar、arXiv 都没查到正式发表版本（前端标「未查到发表版本」，不说「没发表」）。没查过时没有这个字段。 */
  preprint?: Bool
  /** 查到的发表处（期刊/会议名或 journal_ref）；没查到时没有。 */
  venue?: string
  /** 正式发表版本的 DOI（不带 https://doi.org/）；没查到时没有。 */
  doi?: string
  /** true = arXiv 上作者写的是 To appear / Accepted 等，前端标「已录用」。 */
  accepted?: Bool
  /** 发表处简称（CVPR、J. Amer. Math. Soc.）；取不到时没有。 */
  venue_short?: string
  /** 正式发表年份（Crossref 或名称里写明的），不用 arXiv 首发年份；取不到时没有。 */
  venue_year?: Num
  cls?: string
  why?: string
  source?: string
  added_by?: string
  /** DOI 论文（编号 doi:…）：收录时核对过的公开全文 PDF。 */
  pdf?: string
  /** 物理/工程论文：Lean 不核对的建模假设（审计台 AI 收录时写）。 */
  model?: string
  skip_reports?: Bool | Array<{ user?: string; issue?: Num; form?: string }>
  /** 醒目标签：知名作者或里程碑论文，只用于提示，不影响排序。 */
  spotlight?: string
}

export interface ClaimLead {
  label?: string
  severity?: string
}

export interface Claim {
  status?: string
  auditors?: string[]
  user?: string
  at?: string
  leads?: ClaimLead[]
  check_for?: string
}

export interface Paper {
  id: string
  title?: string
  statements?: Num
  proved?: Num
  disproved?: Num
  ours?: Num
  pending?: Num
  misprint?: Num
  substantive?: Bool
  topic?: string
  citations_checked?: Bool
  citations?: Num
  /** 后端 tools/venue.py 查的：true = OpenAlex、Semantic Scholar、arXiv 都没查到正式发表版本（前端标「未查到发表版本」，不说「没发表」）。没查过时没有这个字段。 */
  preprint?: Bool
  /** 查到的发表处（期刊/会议名或 journal_ref）；没查到时没有。 */
  venue?: string
  /** 正式发表版本的 DOI（不带 https://doi.org/）；没查到时没有。 */
  doi?: string
  /** true = arXiv 上作者写的是 To appear / Accepted 等，前端标「已录用」。 */
  accepted?: Bool
  /** 发表处简称（CVPR、J. Amer. Math. Soc.）；取不到时没有。 */
  venue_short?: string
  /** 正式发表年份（Crossref 或名称里写明的），不用 arXiv 首发年份；取不到时没有。 */
  venue_year?: Num
}

export interface SubmissionClaim {
  label?: string
  status?: string
  severity?: string
  rerun?: string
  agrees?: Bool
}

export interface ConfirmedLead {
  label?: string
  severity?: string
}

export interface Submission {
  paper: string
  user?: string
  issue?: Num
  at?: string
  status?: string
  summary?: string
  n?: Num
  fails?: Num
  rerun_ok?: Bool
  claims?: SubmissionClaim[]
  confirmed?: ConfirmedLead[]
  points?: Num
  unconfirmed?: ConfirmedLead[]
  accepted_at?: string
  submitted_at?: string
}

export interface FindingChecks {
  lean?: Bool
  python?: Bool
  version?: Bool
  human?: Bool
  author?: Bool
}

export interface Finding {
  paper: string
  sev?: string
  title?: string
  text?: string
  script?: string
  paper_title?: string
  checks?: FindingChecks
  source?: string
  ref?: string
  issue?: Num
  version?: string
  /** 物理/工程论文：Lean 不核对的建模假设（审计台 AI 收录时写）。有就标「数学推导已确认，物理模型未核」（AUDIT_STANDARD 第 1 节）。 */
  model?: string
  /** 没有 arXiv 版本、以 DOI 收录的论文的 DOI（docs/DOI_PAPERS.md）。 */
  doi?: string
  /** 公示时间（ISO）；早期结果没有。 */
  at?: string
}

export interface LeanQueueItem {
  id: string
  paper: string
  label?: string
  severity?: string
  users?: string[]
  issues?: string[]
  aliases?: string[]
  lean?: {
    status?: string
    detail?: string
    checks?: FindingChecks
    version?: string
    confirmed_by?: string[]
  }
}

export interface LeanReview {
  user?: string
  issue?: Num
  verdict?: string
  note?: string
  at?: string
}

export interface LeanEquiv {
  other: string
  user?: string
  issue?: Num
}

export interface LeanResult {
  kind?: string
  user?: string
  issue?: Num
  at?: string
  module?: string
}

export interface LeanFormSkipped {
  label?: string
  why?: string
  original?: string
}

export interface LeanForm {
  id: string
  paper: string
  user?: string
  issue?: Num
  at?: string
  version?: string
  skipped?: LeanFormSkipped[]
  all_skipped?: Bool
  /** 按审计包规则交的：每条附证明或反例，证明成立也要第二版等价才计分。 */
  package?: Bool
}

/** 有人对确认提出异议：status=open 时公示暂停。 */
export interface LeanReport {
  user?: string
  issue?: Num
  at?: string
  status?: string
  /** 公示前审计台 AI 自动开的写法复核（靠复核冻结的证伪），不是有人提异议。 */
  auto?: boolean
}

/** 审计台 AI 的自动关卡：版本核对、Python 重算、定性，通过后当场公示（publish_at 是公示时间）。 */
export interface LeanJudge {
  severity?: string
  agree?: Bool
  version?: { latest?: string; ok?: Bool; corrected_in?: string }
  recompute?: { ok?: Bool }
  passed?: Bool
  publish_at?: string
  at?: string
}

export interface LeanClaim {
  id: string
  form: string
  paper: string
  user?: string
  label?: string
  original?: string
  plain?: string
  status?: string
  reviews?: LeanReview[]
  equiv?: LeanEquiv[]
  reports?: LeanReport[]
  judge?: LeanJudge
  result?: LeanResult | null
  severity?: string
  checked?: { user?: string; at?: string }
  /**
   * 后端算好的判定，页面只读、不自己推导。两种形状：
   * - 列表索引 lean_index.json：一个代码（见 lib/desk.ts viewStep）。
   * - lean.json / lean_list.json：一个对象（tools/ci.py claim_view），代码在 step 里。
   * 旧数据没有这个字段。
   */
  view?: string | LeanView
  /** 进展是 corrected 时：论文在哪个版本改正了（只有列表索引带；别处读 judge.version.corrected_in） */
  corrected_in?: string
}

export interface LeanView {
  /** 另一人独立写的版本和它证出了等价（不看这条是证明还是证伪）。 */
  equiv?: boolean
  /** Lean 证伪，且另一人独立写的第二版与它证明等价。 */
  confirmed?: boolean
  /** 已公示：确认 + 过了自动关卡（或维护者核对过）+ 没有开着的异议。 */
  public?: boolean
  /** 「Lean 确认」走到哪一步的代码，取值见 lib/desk.ts viewStep。 */
  step?: string
}

export interface LeanData {
  forms?: Record<string, LeanForm>
  claims?: Record<string, LeanClaim>
  /** 物理/工程论文：{论文编号: Lean 不核对的建模假设}。这些论文的「确认」只到数学推导（AUDIT_STANDARD 第 1 节）。 */
  models?: Record<string, string>
}

/** data/lean_detail.json：展开、搜索时才用的文字（tools/web_data.py），键和 lean 一致。 */
export interface LeanDetail {
  /** 形式化编号 → 跳过的结论及理由（LeanForm.skipped） */
  forms?: Record<string, LeanFormSkipped[]>
  /** 命题编号 → 标题和白话说明 */
  claims?: Record<string, { label?: string; plain?: string }>
}

export interface LeaderboardEntry {
  user: string
  points?: Num
  clue_points?: Num
  lean_points?: Num
  /** Lean 流程上线前用内部流水线记的分：只作荣誉记录，不计入 points。 */
  early_points?: Num
  reviewed?: Num
  pending?: Num
  recommended?: Num
  rank?: Num
  lean?: Record<string, Num>
  sev?: Record<string, Num>
}

/** data/lean_credits.json：按 user × paper × kind 记录的 Lean 计分明细。 */
export interface LeanCredit {
  user: string
  paper?: string
  /** 这笔分对应的命题（A1634.claim_8）或形式化编号；AI4math 的历史分没有。 */
  ref?: string
  /** 审计分附带全篇已审完的主结论数。 */
  finished?: number
  total?: number
  complete?: boolean
  source?: string
  kind?: string
  count?: Num
  mult?: Num
  points?: Num
}

export interface Badge {
  user: string
  badge?: string
  no?: Num
  since?: string
  note?: string
}

/** data/agents.json 的一行：一个模型、一个 Harness，或矩阵里的一格（tools/agents.py 生成）。 */
export interface AgentRow {
  name?: string
  model?: string
  harness?: string
  provider?: string
  points?: Num
  /** 审完的论文篇数 */
  audit?: Num
  /** 证出主定理的篇数 */
  main?: Num
  formalise?: Num
  prove?: Num
  problem?: Num
  users?: Num
  /** 按推理强度分的分数；全是 unknown 时省略。 */
  efforts?: Record<string, Num>
}

/** data/agents.json：模型榜。模型、Harness、推理强度都是提交者自报的。 */
export interface AgentsData {
  models?: AgentRow[]
  harnesses?: AgentRow[]
  matrix?: AgentRow[]
  /** 模型、Harness 都没报的分。 */
  unreported?: { points?: Num; users?: Num }
  /** 没报模型的分（含两样都没报的）：不进模型榜和组合。 */
  no_model?: { points?: Num; users?: Num }
  /** 没报 Harness 的分（含两样都没报的）：不进 Harness 榜和组合。 */
  no_harness?: { points?: Num; users?: Num }
}

/** data/activity.json：每个用户按北京时间日期记录当天得的 Lean 分。 */
export interface ActivityData {
  updated?: string
  users?: Record<string, Record<string, Num>>
}

/** data/ai_usage.json 的一行：审计台 AI 的一轮巡检（tools/lean_desk.py ai_record 写，最近 1000 轮）。 */
export interface AiUsageRow {
  at: string
  /** 巡检车道：fast（审核、关卡等等回复的活）或 slow（要编译 Lean 的活）；没有就是两条一起跑的旧记录。 */
  lane?: 'fast' | 'slow' | 'all'
  seconds?: number
  limits?: Record<string, number>
  /** 本轮单独接回的外部清理命题，仍需经过正常复核。 */
  legacy_claims?: string[]
  /** Pirten 要求或连续限流触发的最早恢复时间，Unix 秒。 */
  pirten_retry_at?: number
  /** 这一轮每类活做成了几件（出错的不算）。 */
  done?: Record<string, number>
  errors?: number
  /** 各模型调用次数：step / strong / backup / free 等。 */
  calls?: Record<string, number>
  /** 本轮出现的渠道不可用报错：401/403 密钥失效、402/花费上限额度用完（按渠道名记）。 */
  auth_errors?: Record<string, string>
  /** 因缺少第二家独立模型（如免费池限流/冷却）推迟到下一轮的数量（按活的类型记）。 */
  deferred?: Record<string, number>
  /** 本轮记录后的核心积压快照，方便估算清空时间。 */
  backlog?: { review?: number; judge?: number; second?: number; equiv?: number }
  /** 是否触发了本轮总时长上限提前收尾。 */
  budget_reached?: boolean
  /** 本轮并行的分片数（快/慢车道多片并发时记录）。 */
  shards?: number
  /** 服务商账单：本期已用、总额度（元）。 */
  used?: number
  total?: number
  currency?: string
  /** 这一轮花的钱。 */
  cost?: number
}

/** data/proposals.json：别人推荐的论文。机器人查重、查分类后进这里，审计台 AI 判断能不能用 Lean 审计。note 是推荐理由。 */
export interface Proposal {
  id: string
  requested_doi?: string
  title?: string
  year?: Num
  field?: string
  topic?: string
  user?: string
  issue?: Num
  at?: string
  status?: 'pending' | 'accepted' | 'rejected' | 'error' | string
  note?: string
  claim?: string
  why?: string
  decided_at?: string
}

/** data/progress.json：每个参与者的论文和命题走到哪一步（tools/lean_desk.py user_progress 写，判定和 desk.py mine 同一份）。前端只显示，不自己推导。 */
export type ProgressTone = 'todo' | 'wait' | 'good' | 'problem' | 'minor' | 'neutral'
export interface ProgressKind { stage: number; tone: ProgressTone; say: string }
/** 首屏摘要只带 k，展开后同一版的 progress.json 才提供编号和说明。 */
export interface ProgressRow { id?: string; k: string; label?: string; why?: string; since?: string }
export interface ProgressHistoryRow {
  id: string; label: string; why: string; replacement: string; matched: boolean
}
/** 派给这个人的复核（k=duty，还没交第二版）和交了第二版、等他证等价的（k=peer_equiv）。和 desk.py mine 的同一份。 */
export interface ProgressDuty {
  id: string; k: 'duty' | 'peer_equiv' | string; paper: string; title: string; next: string; say: string
  label?: string; since?: string; until?: string; of?: string
}
export interface ProgressPaper {
  paper: string
  title: string
  rows: ProgressRow[]
  /** 历史提交的条目，不进进度条或待办。旧数据没有。 */
  history?: ProgressHistoryRow[]
  historyCount?: number
  missing?: string[]
  /** 领了还没交：领取时间 */
  claimed?: string
  /** 这篇要不要你的 AI 动手（有待办、缺主结论没写、或领了还没交） */
  act: boolean
  stages: number[]
  todo: number
  wait: number
  done: number
}
export interface ProgressUser {
  user: string; points: number; todo: number; wait: number; done: number
  /** 要你的 AI 动手的论文篇数 */
  act_papers: number
  /** 领了还没交的篇数 */
  claimed: number
  papers: ProgressPaper[]
  /** 交一份审一份：手里的复核。旧数据没有。 */
  duties?: ProgressDuty[]
}
export interface ProgressData {
  schema: number
  stages: string[]
  kinds: Record<string, ProgressKind>
  users: Record<string, ProgressUser>
}

/** data/owners.json（tools/lean_desk.py claim_owners）：每条没走完的命题现在等谁。前端只翻译，不自己推导。 */
export interface OwnersData {
  schema: number
  /** [用户名（'' 是还没人接，desk-ai 是审计台 AI）, says 的代码] */
  owners: Record<string, [string, string]>
  says: Record<string, string>
}

/** data/duties.json（tools/lean_desk.py DUTIES）：派出去、还没交的复核，按命题编号。租期 DUTY_HOURS 小时，过期的机器人每小时收回。 */
export type DutiesData = Record<string, { user: string; at: string; issue?: number; paper?: string }>

/** data/bulletin.json：公告栏要的行和字段（tools/web_data.py bulletin），形状和各自的原文件一致。 */
export type BulletinData = Pick<DataMap, 'overview' | 'tasks' | 'lean_credits' | 'findings' | 'activity'>

export interface DashboardData {
  schema: 1
  updated: string
  completed: number
  as_of: string
  submissions: LeanForm[]
  usage: AiUsageRow[]
  legacy: number
  alerts: string[]
  queue: Record<string, {
    count: number
    items: Array<{ id: string; paper: string; label?: string; user?: string; tag?: string }>
  }>
}

export interface DataMap {
  dashboard: DashboardData
  profiles: { tasks: Task[]; proposals: Proposal[]; progress: ProgressData }
  bulletin: BulletinData
  activity: ActivityData
  overview: Overview
  directions: Direction[]
  tasks: Task[]
  proposals: Proposal[]
  claims: Record<string, Claim>
  papers: Paper[]
  submissions: Submission[]
  findings: Finding[]
  lean_queue: LeanQueueItem[]
  lean: LeanData
  /** data/lean_index.json，读入时还原成 lean.json 的形状（lib/lean.ts leanFromIndex） */
  lean_index: LeanData
  lean_detail: LeanDetail
  leaderboard: LeaderboardEntry[]
  badges: Badge[]
  lean_credits: LeanCredit[]
  agents: AgentsData
  ai_usage: AiUsageRow[]
  progress: ProgressData
  owners: OwnersData
  duties: DutiesData
}

export type DataName = keyof DataMap
