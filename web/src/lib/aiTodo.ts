import type { AiUsageRow, LeanData, Proposal } from './types'

/**
 * 审计台 AI 现在排着的活，照搬 tools/ai_desk.py 的 todo()：那边改了规则，这里要一起改。
 * lean.json 里 AI 记的重试次数（ai_review、ai_hunt……）没进 LeanClaim 类型，这里按宽松对象读。
 */
const AI_USER = 'desk-ai'
const TRIES = 3 // 同一件事最多跨几轮巡检重试
const HUNT_TRIES = 3 // 找反例：没做完的最多试三轮；AI 判断成立的不再试
/** 没有巡检记录时的默认每轮配额，和 ai_desk.py 的 LIMITS 一致。 */
const LIMITS: Record<string, number> = { review: 10, cover: 10, hunt: 3, second: 3, differ: 3, judge: 3, screen: 30 }

type Rec = Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any

export interface TodoItem {
  id: string
  paper: string
  label: string
  user: string
  issue: number
}

export interface TodoStage {
  key: 'review' | 'appeal' | 'cover' | 'hunt' | 'second' | 'differ' | 'judge' | 'screen'
  label: string
  what: string
  /** 排着等 AI 做的。 */
  items: TodoItem[]
  /** AI 试满次数还没做完、不再做的（要人看）。 */
  gaveUp: number
  /** 只用于找反例：AI 判断命题成立、不再找的（等人用 Lean 证明成立）。 */
  holds?: number
  /** 每轮巡检最多做几件。 */
  limit: number
  /** 按每轮配额清完要几轮。 */
  rounds: number
}

export interface AiTodoModel {
  stages: TodoStage[]
  total: number
  /** 最慢的那一类要几轮清完。 */
  rounds: number
  /** 最近几轮平均每轮用时（分钟）、花费（元）。 */
  minutesPerRound: number | null
  costPerRound: number | null
  remaining: number | null
  lastRound: string | null
}

const tries = (x: Rec | undefined, k = 'tries') => Number((x || {})[k] || 0)
const lower = (v: unknown) => String(v || '').toLowerCase()

function confirmed(c: Rec, claims: Record<string, Rec>): boolean {
  if (c.status !== 'refuted') return false
  return (c.equiv || []).some((e: Rec) => {
    const d = claims[e.other]
    return d && d.status !== 'retired' && lower(d.user) !== lower(c.user)
  })
}

const secondId = (cid: string) => {
  const [fid, name] = cid.split('.')
  return `${fid}s${(name || '').split('_')[1]}`
}

export function buildAiTodo(
  lean: LeanData | null | undefined,
  usage?: AiUsageRow[] | null,
  proposals?: Proposal[] | null,
): AiTodoModel {
  const claims = (lean?.claims || {}) as Record<string, Rec>
  const forms = (lean?.forms || {}) as Record<string, Rec>
  const cs = Object.values(claims)
  const fs = Object.values(forms)

  const byForm = new Map<string, Rec[]>()
  cs.forEach((c) => { const l = byForm.get(c.form) || []; l.push(c); byForm.set(c.form, l) })

  const human = (x: Rec) => x.user !== AI_USER

  // 审核：有待审命题、AI 还没审过的形式化
  const reviewAll = fs.filter((f) => human(f)
    && (byForm.get(f.id) || []).some((c) => c.status === 'pending')
    && !(byForm.get(f.id) || []).some((c) => (c.reviews || []).some((r: Rec) => r.user === AI_USER)))
  const review = reviewAll.filter((f) => tries(f.ai_review) < TRIES)

  const appealAll = cs.filter((c) => (c.appeal || {}).status === 'open')
  const appeal = appealAll.filter((c) => tries(c.appeal) < TRIES)

  // 补清点覆盖率：早期没清点的形式化（有存活命题才值得补）
  const alive = new Set(cs.filter((c) => ['frozen', 'proved', 'refuted'].includes(c.status)).map((c) => c.form))
  const coverAll = fs.filter((f) => human(f) && !f.second_of && !f.all_skipped && alive.has(f.id)
    && !((f.coverage || {}).results))
  const cover = coverAll.filter((f) => tries(f.ai_cover) < TRIES)

  // 找反例：冻结了、还没人证明或证伪的命题
  const huntAll = cs.filter((c) => c.status === 'frozen' && !c.result && !c.attached && human(c))
  const huntHolds = huntAll.filter((c) => (c.ai_hunt || {}).holds)
  const hunt = huntAll.filter((c) => !(c.ai_hunt || {}).holds && tries(c.ai_hunt) < HUNT_TRIES)

  // 第二版与等价：证伪的命题，和审计包里证明成立的命题（等价了证明才计分），还差独立第二版等价的；证伪的先做
  const needsSecond = (c: Rec) => c.status === 'refuted' || (c.status === 'proved' && !!(forms[c.form] || {}).package)
  const secondAll = cs.filter((c) => needsSecond(c) && !(c.equiv || []).length)
  const second = secondAll.filter((c) => (forms[secondId(c.id)] ? tries(c.ai_equiv) : tries(c.ai_second)) < TRIES)

  // 两版哪里不同：等价试满还没证出的，两家模型对照原文判断是哪一版读错了（differ()）
  const differAll = cs.filter((c) => needsSecond(c) && !(c.equiv || []).length && !c.differ
    && !!forms[secondId(c.id)] && tries(c.ai_equiv) >= TRIES)
  const differ = differAll.filter((c) => tries(c.ai_differ) < TRIES)

  // 定性：已确认、还没过自动关卡的
  const judgeAll = cs.filter((c) => confirmed(c, claims) && !c.judge && !c.checked)
  const judge = judgeAll.filter((c) => Number(c.judge_tries || 0) < TRIES)

  // 推荐的论文：判断能不能用 Lean 审计（screens()，先推荐的先判）
  const screenAll = ((proposals || []) as Rec[]).filter((p) => p.status === 'pending')
  const screen = screenAll.filter((p) => Number(p.tries || 0) < TRIES)

  const issueOf = (x: Rec) => Number(x.issue || (x.result || {}).issue || forms[x.form]?.issue || 0)
  const fromForm = (f: Rec): TodoItem => ({
    id: f.id, paper: String(f.paper || ''), user: String(f.user || ''), issue: issueOf(f),
    label: `${(byForm.get(f.id) || []).length} 条命题`,
  })
  const fromClaim = (c: Rec): TodoItem => ({
    id: c.id, paper: String(c.paper || ''), user: String(c.user || ''), issue: issueOf(c), label: String(c.label || ''),
  })
  const fromProposal = (p: Rec): TodoItem => ({
    id: String(p.id), paper: String(p.id), user: String(p.user || ''), issue: Number(p.issue || 0), label: String(p.title || ''),
  })
  const newest = (xs: TodoItem[]) => xs.sort((a, b) => b.issue - a.issue)

  const rows = (usage || []).filter((r) => r && r.at).slice().sort((a, b) => a.at.localeCompare(b.at))
  const last = rows[rows.length - 1]
  const limits = { ...LIMITS, ...(last?.limits || {}) }
  const recent = rows.slice(-5)
  const avg = (xs: number[]) => (xs.length ? xs.reduce((a, b) => a + b, 0) / xs.length : null)
  const minutes = avg(recent.filter((r) => typeof r.seconds === 'number').map((r) => (r.seconds as number) / 60))
  const cost = avg(recent.filter((r) => typeof r.cost === 'number').map((r) => r.cost as number))
  const bill = [...rows].reverse().find((r) => typeof r.used === 'number' && typeof r.total === 'number')

  const stage = (key: TodoStage['key'], label: string, what: string, items: TodoItem[], all: number, limit: number, keep = false): TodoStage => ({
    key, label, what, items: keep ? items : newest(items), gaveUp: all - items.length, limit,
    rounds: items.length ? Math.ceil(items.length / Math.max(1, limit)) : 0,
  })

  const stages: TodoStage[] = [
    stage('review', '审核新提交', '大家交的形式化：逐条对照原文，冻结或标为有争议', review.map(fromForm), reviewAll.length, limits.review),
    stage('appeal', '复审申诉', '提交者认为 AI 判错了，再看一次', appeal.map(fromClaim), appealAll.length, limits.review),
    stage('cover', '补清点覆盖率', '早期的形式化，补清点论文里哪些结论没编码', cover.map(fromForm), coverAll.length, limits.cover),
    { ...stage('hunt', '冻结命题找反例', '已冻结、还没人证明或证伪的命题，AI 试着证伪', hunt.map(fromClaim), huntAll.length - huntHolds.length, limits.hunt),
      holds: huntHolds.length },
    stage('second', '第二版与等价', '已证伪的命题和审计包里证明成立的命题，AI 盲写独立第二版并证明等价', 
      [...newest(second.filter((c) => c.status === 'refuted').map(fromClaim)), ...newest(second.filter((c) => c.status !== 'refuted').map(fromClaim))],
      secondAll.length, limits.second, true),
    stage('differ', '两版为何不等价', '等价试满没证出的：两家模型对照原文判断哪一版读错了；第二版错就重写，原形式化错就通知提交者',
      [...newest(differ.filter((c) => c.status === 'refuted').map(fromClaim)), ...newest(differ.filter((c) => c.status !== 'refuted').map(fromClaim))],
      differAll.length, limits.differ, true),
    stage('judge', '定性与关卡', '两版等价已确认的问题：核对版本、Python 重算、定性', judge.map(fromClaim), judgeAll.length, limits.judge),
    stage('screen', '判断推荐论文', '别人推荐的论文：能不能用 Lean 审计，能的进审计池', screen.map(fromProposal), screenAll.length, limits.screen, true),
  ]

  return {
    stages,
    total: stages.reduce((a, s) => a + s.items.length, 0),
    rounds: Math.max(0, ...stages.map((s) => s.rounds)),
    minutesPerRound: minutes,
    costPerRound: cost,
    remaining: bill ? Math.max(0, (bill.total as number) - (bill.used as number)) : null,
    lastRound: last?.at || null,
  }
}

/** 北京时间的「12-11 17:08」。 */
export function bjTime(iso: string | number): string {
  const d = new Date(iso)
  if (Number.isNaN(d.getTime())) return '—'
  const p = new Intl.DateTimeFormat('zh-CN', {
    timeZone: 'Asia/Shanghai', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hour12: false,
  }).formatToParts(d)
  const g = (t: string) => p.find((x) => x.type === t)?.value || ''
  return `${g('month')}-${g('day')} ${g('hour')}:${g('minute')}`
}
