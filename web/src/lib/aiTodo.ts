import { backlogPoints, drainRate, type Drain } from './aiProgress'
import type { AiUsageRow, LeanData, Proposal } from './types'

/**
 * 审计台 AI 现在排着的活，照搬 tools/ai_desk.py 的 todo()、misformal_todo()、main_todo() 和 sweep() 的两条车道：那边改了规则，这里要一起改。
 * lean.json 里 AI 记的重试次数（ai_review、ai_hunt……）没进 LeanClaim 类型，这里按宽松对象读。
 */
const AI_USER = 'desk-ai'
const TRIES = 3 // 同一件事最多跨几轮巡检重试
/** 参与者优先交第二版，带 review_first 的新提交超时后由独立任务补盲写。 */
export const PEER_SECOND = true
/** 新命题还需通过双份原文审核。旧命题按各自提交时的流程处理。 */
export const PEER_FREEZE = true
/** 一次性清仓（lean_desk.PEER_CUTOFF）：交一份审一份上线前交的形式化照老办法全由审计台 AI 做——待审的立刻审核，
 * 证伪和审计包证明缺第二版的由 AI 盲写、证等价；不派人。已经派出去的复核照旧、AI 不抢。 */
export const PEER_CUTOFF = '2026-12-15T06:49:57Z'
const LEGACY_HANDOFF = '2026-12-20T14:22:00Z'
const REVIEW_FALLBACK_HOURS = 24 // lean_desk.REVIEW_FALLBACK_HOURS
const DUTY_HOURS = 24 // lean_desk.DUTY_HOURS：复核租期
const PEER_GRACE_HOURS = 48 // 参与者的第二版交上来后，留给大家证等价的时间；过了才裁判（lean_desk.PEER_GRACE_HOURS）
const SECOND_REDOS = 1 // lean_desk.SECOND_REDOS：两版证不出等价、判不出原版错时，第二版最多重写几次
const HUNT_TRIES = 3 // 找反例：没做完的最多试三轮；AI 判断成立的不再试
const HUNT_PER_PAPER = 5 // 与 ai_desk._cap_hunts 一致，已用掉的名额也算在内
/** 没有巡检记录时的默认每轮配额，和 ai_desk.py 的 LIMITS 一致。 */
const LIMITS: Record<string, number> = { review: 10, misformal: 5, main: 30, cover: 30, hunt: 3, second: 3, differ: 3, judge: 3, screen: 30 }

type Rec = Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any

export interface TodoItem {
  id: string
  paper: string
  label: string
  user: string
  issue: number
  /** 并进来的子类的名字（申诉、判两版不同），展开列表里标出来。 */
  tag?: string
}

export type LaneKey = 'fast' | 'slow'

export interface TodoStage {
  key: 'review' | 'judge' | 'misformal' | 'screen' | 'cover' | 'main' | 'hunt' | 'second'
  lane: LaneKey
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
  /** 并进这一类的子类：审核里的申诉（共用配额）、第二版里的判两版不同（自己的配额）。 */
  sub?: { label: string; count: number; limit?: number }
}

export interface TodoLane {
  key: LaneKey
  label: string
  what: string
  stages: TodoStage[]
  total: number
  /** 这条车道最慢的那一类要几轮清完。 */
  rounds: number
  /** 这条车道最近几轮平均每轮用时（分钟）、花费（元）。 */
  minutesPerRound: number | null
  costPerRound: number | null
}

export interface AiAuthError {
  provider: string
  error: string
  lane: string
  at: string
}

export interface AiTodoModel {
  lanes: TodoLane[]
  /** 两条车道的所有类，按巡检顺序。 */
  stages: TodoStage[]
  total: number
  /** 清完两条车道要花的钱（元）；没有待办，或有活的车道缺花费记录时为 null。 */
  cost: number | null
  remaining: number | null
  lastRound: string | null
  /** 第二版与等价的队列净减少速度（近 6 小时的积压快照，含试满停住的）；记录不够或太旧时为 null。 */
  drain: Drain | null
  /** 第二版这一类现在排队的：按没重写过、重写过分，和其中清仓批次的件数。 */
  rewrites: number[]
  legacy: number
  /** 各车道最近一轮出现的渠道不可用（密钥失效或额度用完）；恢复后新一轮无报错即自动消失。 */
  authErrors: AiAuthError[]
}

const tries = (x: Rec | undefined, k = 'tries') => Number((x || {})[k] || 0)
const lower = (v: unknown) => String(v || '').toLowerCase()

// 「有没有独立的等价版本」「算不算 Lean 确认」由后端算好写在 claim.view（tools/ci.py claim_view），这里只读。
const equivalent = (c: Rec): boolean => c.view?.equiv === true
const confirmed = (c: Rec): boolean => c.view?.confirmed === true

const secondId = (cid: string) => {
  const [fid, name] = cid.split('.')
  return `${fid}s${(name || '').split('_')[1]}`
}

const roundsOf = (n: number, limit: number) => (n ? Math.ceil(n / Math.max(1, limit)) : 0)

// ci.same 除了忽略大小写和多余空白，也按编号认出 “Theorem 7” 和 “Thm. 7”。
const kinds = new Map<string, string>()
for (const group of ['theorem thm théorème theoreme', 'lemma lem lemme', 'proposition prop', 'corollary cor corollaire', 'example ex',
  'definition def', 'conjecture', 'remark', 'table', 'figure', 'algorithm', 'construction',
  'claim', 'observation', 'equation eq eqs']) {
  const names = group.split(' ')
  for (const name of names) kinds.set(name, names[0])
}

function labelAtoms(label: string) {
  const atoms = new Set<string>()
  let kind: string | undefined
  for (const token of label.match(/[a-zéè]+|\d+(?:\.\d+)*/g) || []) {
    if (/^\d/.test(token)) {
      if (kind) atoms.add(kind + ' ' + token)
    } else if (token !== 'and' && token !== 'or') {
      kind = kinds.get(token) || kinds.get(token.replace(/s+$/, ''))
    }
  }
  return atoms
}

function capHunts(forms: Rec[], claims: Rec[], candidates: Rec[]) {
  const main = new Map<string, string>()
  const spent = new Map<string, number>()
  const groups = new Map<string, Rec[]>()
  const norm = (s: unknown) => lower(s).trim().replace(/\s+/g, ' ')
  for (const f of forms) {
    const label = norm(f.coverage?.main)
    if (label && f.paper && !main.has(f.paper)) main.set(f.paper, label)
  }
  for (const c of claims) {
    if (c.ai_hunt?.holds || tries(c.ai_hunt) >= HUNT_TRIES || c.result?.user === AI_USER) {
      spent.set(c.paper, (spent.get(c.paper) || 0) + 1)
    }
  }
  for (const c of candidates) {
    const group = groups.get(c.paper) || []
    group.push(c)
    groups.set(c.paper, group)
  }
  const selected: Rec[] = []
  for (const [paper, group] of groups) {
    const left = HUNT_PER_PAPER - (spent.get(paper) || 0)
    if (left <= 0) continue
    if (group.length > left) {
      const label = main.get(paper)
      const atoms = labelAtoms(label || '')
      const priority = (c: Rec) => {
        const name = norm(c.label)
        const isMain = label && (label === name || [...labelAtoms(name)].some((a) => atoms.has(a)))
        return (isMain ? 0 : 2) + (tries(c.ai_hunt) ? 0 : 1)
      }
      group.sort((a, b) => priority(a) - priority(b) || a.id.localeCompare(b.id))
    }
    selected.push(...group.slice(0, left))
  }
  return selected
}

export function buildAiTodo(
  lean: LeanData | null | undefined,
  usage?: AiUsageRow[] | null,
  proposals?: Proposal[] | null,
  { peerSecond = PEER_SECOND, peerFreeze = PEER_FREEZE && peerSecond, now = Date.now(), duties = null, cutoff = PEER_CUTOFF }:
    { peerSecond?: boolean; peerFreeze?: boolean; now?: number; duties?: Record<string, { at?: string }> | null; cutoff?: string } = {},
): AiTodoModel {
  const claims = (lean?.claims || {}) as Record<string, Rec>
  const forms = (lean?.forms || {}) as Record<string, Rec>
  const cs = Object.values(claims)
  const fs = Object.values(forms)

  const byForm = new Map<string, Rec[]>()
  cs.forEach((c) => { const l = byForm.get(c.form) || []; l.push(c); byForm.set(c.form, l) })

  const human = (x: Rec) => x.user !== AI_USER
  const alive = new Set(cs.filter((c) => ['frozen', 'proved', 'refuted'].includes(c.status)).map((c) => c.form))

  // ---- 快车道：等着回复的人在等的活 ----
  // 审核：有待审命题、AI 还没审过的形式化
  // 新提交按命题核对两版。旧提交整份等待复核或到期。
  const hoursSince = (at: unknown) => { const t0 = Date.parse(String(at || '')); return Number.isFinite(t0) ? (now - t0) / 3600e3 : Infinity }
  const leased = (cid: string) => !!duties?.[cid] && hoursSince(duties[cid].at) < DUTY_HOURS
  // 清仓批次（lean_desk.legacy）：形式化在截止时间之前交
  const legacy = (c: Rec) => { const at = String((forms[c.form] || {}).at || ''); return !!at && at < cutoff }
  const blindSecond = (c: Rec) => (forms[secondId(c.id)] || {}).second_of === c.id
  const unreviewed = (c: Rec) => c.status === 'pending' && !(c.reviews || []).some((r: Rec) => r.user === AI_USER)
  // 待审命题只认和派来的盲写第二版证出的等价（lean_desk.blind_equivalent）
  const blindEquivalent = (c: Rec) => {
    const b = claims[secondId(c.id) + '.claim_1']
    return !!b && (forms[secondId(c.id)] || {}).second_of === c.id && b.status !== 'retired' && lower(b.user) !== lower(c.user)
      && (c.equiv || []).some((e: Rec) => e.other === b.id)
  }
  // AI 审核按整份形式化审：这份里有人在写或刚交第二版（不到 24 小时）时整份先不审
  const inReview = (c: Rec) => leased(c.id) || (blindSecond(c) && hoursSince(forms[secondId(c.id)].at) < REVIEW_FALLBACK_HOURS)
  const dueClaim = (f: Rec, c: Rec) => (legacy(c) && !blindSecond(c)) || (hoursSince(f.at) >= REVIEW_FALLBACK_HOURS
    && (!forms[secondId(c.id)] || hoursSince(forms[secondId(c.id)].at) >= REVIEW_FALLBACK_HOURS))
  const reviewAll = fs.filter((f: Rec): boolean => {
    if (!human(f)) return false
    const open = (byForm.get(f.id) || []).filter(unreviewed)
    if (f.review_first) return open.some((c: Rec) => {
      const b = claims[secondId(c.id) + '.claim_1']
      return blindSecond(c) && !!b && b.status !== 'retired' && lower(b.user) !== lower(c.user)
        && (!c.ai_pair || blindEquivalent(c))
    })
    if (!peerFreeze) return open.length > 0
    return !open.some(inReview) && open.some((c) => dueClaim(f, c))
  })
  const review = reviewAll.filter((f) => tries(f.ai_review) < TRIES)
  // 申诉和审核共用 review 配额，排在审核后面（todo() 的 forms + appeals）
  const appealAll = cs.filter((c) => (c.appeal || {}).status === 'open')
  const appeal = appealAll.filter((c) => tries(c.appeal) < TRIES)

  // 定性：已确认、还没过自动关卡的（先证伪的先做，oldest_first）
  const judgeAll = cs.filter((c) => confirmed(c) && !c.judge)   // 维护者核对过的也要定性（和 ai_desk.todo 同口径）
  const judge = judgeAll.filter((c) => Number(c.judge_tries || 0) < TRIES)
    .sort((a, b) => String((a.result || {}).at || '').localeCompare(String((b.result || {}).at || '')) || String(a.id).localeCompare(String(b.id)))

  // 形式化错误报告：有未处理报告、没作废的命题，报告早的先做（misformal_todo()）
  const firstOpen = (c: Rec) => {
    const xs = (c.reports || []).filter((r: Rec) => r.status === 'open').map((r: Rec) => Number(r.issue || 0))
    return xs.length ? Math.min(...xs) : null
  }
  const misformalAll = cs.filter((c) => c.status !== 'retired' && firstOpen(c) != null)
  const misformal = misformalAll.filter((c) => tries(c.ai_misformal) < TRIES)
    .sort((a, b) => (firstOpen(a) as number) - (firstOpen(b) as number))

  // 推荐的论文：判断能不能用 Lean 审计（screens()，先推荐的先判）
  const screenAll = ((proposals || []) as Rec[]).filter((p) => p.status === 'pending')
  const screen = screenAll.filter((p) => Number(p.tries || 0) < TRIES)

  // ---- 慢车道：要编译 Lean 的活 ----
  // 补清点覆盖率：早期没清点的形式化（有存活命题才值得补）
  const coverAll = fs.filter((f) => human(f) && !f.second_of && !f.all_skipped && alive.has(f.id)
    && !((f.coverage || {}).results))
  const cover = coverAll.filter((f) => tries(f.ai_cover) < TRIES)

  // 补标主定理：清点过、还没标主定理、有活命题的形式化（main_todo()）
  const mainAll = fs.filter((f) => human(f) && !f.second_of && alive.has(f.id)
    && (f.coverage || {}).results && !('main' in (f.coverage || {})))
  const main = mainAll.filter((f) => tries(f.ai_main) < TRIES)

  // 与 lean_desk.superseded_forms / active_second_claims 保持一致：
  // 同一提交者重交新版后，旧版不再排进 hunt 和 proved second；同份里有 disputed 命题不再连坐阻塞已 proved 的命题
  const submissions = fs.filter((f) => human(f) && f.user && f.paper && !f.second_of)
  const latestFormByOwnerPaper = new Map<string, Rec>()
  const submissionKey = (f: Rec) => `${lower(f.user)}|${f.paper}`
  submissions.forEach((f) => {
    const k = submissionKey(f)
    const prev = latestFormByOwnerPaper.get(k)
    if (!prev || Number(f.issue || 0) > Number(prev.issue || 0)) latestFormByOwnerPaper.set(k, f)
  })
  const superseded = new Set(submissions
    .filter((f) => Number(f.issue || 0) < Number(latestFormByOwnerPaper.get(submissionKey(f))?.issue || 0))
    .map((f) => f.id))
  const latestRefutedLabels = new Set(
    cs.filter((c) => c.status === 'refuted' && !superseded.has(c.form))
      .map((c) => {
        const f = forms[c.form] || {}
        return `${lower(f.user)}|${f.paper || ''}|${lower(c.label).trim()}`
      }),
  )

  // 找反例：冻结了、还没人证明或证伪的命题（跳过已被新版覆盖的旧提交）
  const huntAll = cs.filter((c) => c.status === 'frozen' && !c.result && !c.attached && human(c) && !superseded.has(c.form))
  const huntHolds = huntAll.filter((c) => (c.ai_hunt || {}).holds)
  const candidates = huntAll.filter((c) => !c.ai_hunt?.holds && tries(c.ai_hunt) < HUNT_TRIES)
  const hunt = capHunts(fs, cs, candidates)
  // 名额之外的候选没有试满次数。
  const huntExhausted = huntAll.length - huntHolds.length - candidates.length

  // 第二版与等价：证伪的命题，和审计包里干净最新版上证明成立的命题，还差独立第二版等价的；证伪的先做
  const needsSecond = (c: Rec) => c.status === 'refuted' || (c.status === 'proved' && !!(forms[c.form] || {}).package)
    || (peerFreeze && c.status === 'pending' && human(c) && !(forms[c.form] || {}).second_of && !superseded.has(c.form)
      && (!legacy(c) || (forms[secondId(c.id)] || {}).second_of === c.id))
  const activeSecond = (c: Rec) => {
    if (!needsSecond(c) || (c.status === 'pending' ? blindEquivalent(c) : equivalent(c))) return false
    if (c.status === 'proved') return !superseded.has(c.form)
    if (c.status === 'refuted' && superseded.has(c.form)) {
      const f = forms[c.form] || {}
      return !latestRefutedLabels.has(`${lower(f.user)}|${f.paper || ''}|${lower(c.label).trim()}`)
    }
    return true
  }
  const canWriteSecond = (c: Rec) => !leased(c.id) && (legacy(c) ||
    (c.status === 'pending' && forms[c.form]?.review_first && hoursSince(c.second_redone || forms[c.form].at) >= REVIEW_FALLBACK_HOURS))
  const rows = (usage || []).filter((r) => r && r.at).slice().sort((a, b) => a.at.localeCompare(b.at))
  const schedule = rows.slice().reverse().find((r) => r.limits?.legacy != null)
  const released = new Set(schedule?.legacy_claims || [])
  const secondAll = cs.filter(activeSecond).filter((c) => {
    const partner = forms[secondId(c.id)]
    if (leased(c.id)) return false
    if (schedule?.limits?.legacy === 0 && !released.has(c.id) && legacy(c) && !forms[c.form]?.review_first && c.status !== 'pending'
      && String(c.result?.at || '') < LEGACY_HANDOFF
      && (!partner || lower(partner.user) === AI_USER)) return false
    return !peerSecond || !!partner || canWriteSecond(c)
  })
  const equivTries = (c: Rec) => c.ai_equiv?.auto_key ? TRIES : tries(c.ai_equiv)
  const second = secondAll.filter((c) => (forms[secondId(c.id)] ? equivTries(c) : tries(c.ai_second)) < TRIES)
  const graceOver = (c: Rec) => {
    const f = forms[secondId(c.id)] || {}
    if (!peerSecond || lower(f.user) === AI_USER) return true
    // 等价被作废过的，从作废那一刻重新留时间（同 ai_desk.peer_grace_over）
    const since = [String(f.at || ''), ...((c.vacuous_equiv || []) as Rec[]).map((v) => String(v.revoked_at || ''))].sort().pop() || ''
    const t0 = Date.parse(since)
    return !Number.isFinite(t0) || now - t0 >= PEER_GRACE_HOURS * 3600e3
  }
  // 两版哪里不同：等价试满还没证出的，两家模型对照原文判断是哪一版读错了（differ()）。是第二版的后续，并进第二版这一类
  const differAll = secondAll.filter((c) => !c.differ
    && !!forms[secondId(c.id)] && equivTries(c) >= TRIES && graceOver(c))
  const differ = differAll.filter((c) => tries(c.ai_differ) < TRIES)
  // 判过「说不清」停住、还能接着补证等价或重写第二版的（lean_desk.unclear_next / redo_unclear，每次记录接着做）
  const redos = (c: Rec) => Number(c.second_redos || (c.second_redone ? 1 : 0))
  const saysEquivalent = (c: Rec) => {
    const vs = ((c.differ || {}).verdicts || []) as Rec[]
    return vs.length >= 2 && vs.every((v) => v.equivalent)
  }
  const redo = secondAll.filter((c) => (c.differ || {}).outcome === 'unclear' && !!forms[secondId(c.id)]
    && (redos(c) < SECOND_REDOS || (saysEquivalent(c) && !c.equiv_rescued && (!peerSecond || legacy(c)))))
  // 不算「试满没做完」的：两家模型都判原版读错的已经有结论；参与者的第二版还在宽限期里的是在等，之后会判
  const concluded = secondAll.filter((c) => (c.differ || {}).outcome === 'original').length
  const inGrace = secondAll.filter((c) => !c.differ && !!forms[secondId(c.id)] && equivTries(c) >= TRIES && !graceOver(c)).length

  const queued = [...second, ...redo, ...differ]
  const rewrites = [0, 1].map((n) => queued.filter((c) => Math.min(redos(c), 1) === n).length)

  const issueOf = (x: Rec) => Number(x.issue || (x.result || {}).issue || forms[x.form]?.issue || 0)
  const fromForm = (f: Rec): TodoItem => ({
    id: f.id, paper: String(f.paper || ''), user: String(f.user || ''), issue: issueOf(f),
    label: `${(byForm.get(f.id) || []).length} 条命题`,
  })
  const fromClaim = (c: Rec, tag?: string): TodoItem => ({
    id: c.id, paper: String(c.paper || ''), user: String(c.user || ''), issue: issueOf(c), label: String(c.label || ''),
    ...(tag ? { tag } : {}),
  })
  const fromProposal = (p: Rec): TodoItem => ({
    id: String(p.id), paper: String(p.id), user: String(p.user || ''), issue: Number(p.issue || 0), label: String(p.title || ''),
  })
  const newest = (xs: TodoItem[]) => xs.sort((a, b) => b.issue - a.issue)
  const refutedFirst = (xs: Rec[], tag?: string) => [
    ...newest(xs.filter((c) => c.status === 'refuted').map((c) => fromClaim(c, tag))),
    ...newest(xs.filter((c) => c.status !== 'refuted').map((c) => fromClaim(c, tag))),
  ]

  const last = rows[rows.length - 1]
  const limits = { ...LIMITS, ...(last?.limits || {}) }
  const avg = (xs: number[]) => (xs.length ? xs.reduce((a, b) => a + b, 0) / xs.length : null)
  // 每条车道按自己最近 5 轮估；分车道之前（没有 lane）的记录只在这条车道还没有自己的记录时顶上
  const laneRows = (k: LaneKey) => {
    const own = rows.filter((r) => r.lane === k)
    return (own.length ? own : rows.filter((r) => !r.lane || r.lane === 'all')).slice(-5)
  }
  // 只看最近 5 轮巡检里的账单，避免已停用/删除渠道（如 step）的历史账单永远显示「本期额度已用完」
  const bill = [...rows.slice(-5)].reverse().find((r) => typeof r.used === 'number' && typeof r.total === 'number')

  // 当每轮总时长上限把单轮实际完成件数截在理论配额以下时，按最近几轮真实完成量（饱和轮次）算轮数，避免预计时间过度乐观
  const effectivePerRound = (laneKey: LaneKey, key: string, limit: number) => {
    const rs = laneRows(laneKey)
    const backlogKey = key === 'second' ? 'second' : key === 'review' ? 'review' : key === 'judge' ? 'judge' : null
    const samples = rs
      .filter((r) => {
        const done = Number(r.done?.[key] || 0)
        if (done <= 0) return false
        const left = backlogKey
          ? Number(r.backlog?.[backlogKey] || 0) + (key === 'second' ? Number(r.backlog?.equiv || 0) : 0)
          : 0
        return Boolean(r.budget_reached) || left > 0
      })
      .map((r) => Number(r.done?.[key] || 0))
    const mean = avg(samples)
    return mean == null ? limit : Math.max(1, Math.min(limit, Math.round(mean)))
  }

  const stage = (lane: LaneKey, key: TodoStage['key'], label: string, what: string, items: TodoItem[], all: number, limit: number, keep = false): TodoStage => {
    const cap = effectivePerRound(lane, key, limit)
    return {
      key, lane, label, what, items: keep ? items : newest(items), gaveUp: all - items.length, limit: cap, rounds: roundsOf(items.length, cap),
    }
  }

  const reviewStage: TodoStage = {
    ...stage('fast', 'review', '审核新提交', peerFreeze
      ? '新提交先由 Lean 证明两版等价，审计台 AI 再逐条对照论文，核对两版写法。旧提交按原流程处理。申诉交给另一家模型复审。'
      : '大家交的形式化：逐条对照原文，冻结或标为有争议；提交者申诉的命题换一家模型再看一次',
      [...newest(review.map(fromForm)), ...newest(appeal.map((c) => fromClaim(c, '申诉')))],
      reviewAll.length + appealAll.length, limits.review, true),
    ...(appealAll.length ? { sub: { label: '复审申诉', count: appeal.length } } : {}),
  }
  const secondItems = refutedFirst(second)
  const differItems = refutedFirst(differ, '判两版不同')
  const redoItems = refutedFirst(redo, '重写第二版')
  const secondCap = effectivePerRound('slow', 'second', limits.second)
  const differCap = effectivePerRound('slow', 'differ', limits.differ)
  // 重试、重写会再排队，「每轮做几件」远大于净减少：有近期快照时，这一类的轮数（和跟着算的花费）按净减速度折算
  const drain = drainRate(backlogPoints(rows), now)
  const slowMinutes = avg(laneRows('slow').filter((r) => typeof r.seconds === 'number').map((r) => (r.seconds as number) / 60))
  const drainRounds = (n: number) => (n && drain && drain.perHour > 0 && slowMinutes ? Math.ceil((n / drain.perHour) * 60 / slowMinutes) : 0)
  const secondStage: TodoStage = {
    ...stage('slow', 'second', '第二版与等价', peerSecond
      ? '优先由参与者独立写第二版。新提交在 24 小时后仍无人接手，审计台 AI 单独盲写。参与者交出第二版后 48 小时仍证不出等价，由两家模型对照原文判断分歧。'
      : '已证伪的命题和审计包里证明成立的命题，AI 盲写独立第二版并证明等价；等价试满没证出的，两家模型对照原文判断哪一版读错了；不是原版读错的，第二版用强模型重写（最多 1 次）',
      [...secondItems, ...redoItems, ...differItems], secondAll.length - concluded - inGrace, limits.second, true),
    rounds: Math.max(drainRounds(secondItems.length + redoItems.length + differItems.length), roundsOf(secondItems.length + redoItems.length, secondCap), roundsOf(differItems.length, differCap)),
    ...(differAll.length ? { sub: { label: '两版不同、判谁读错', count: differItems.length, limit: differCap } } : {}),
  }

  const fast: TodoStage[] = [
    reviewStage,
    stage('fast', 'judge', '定性与关卡', '两版等价已确认的问题：核对版本、Python 重算、定性', judge.map((c) => fromClaim(c)), judgeAll.length, limits.judge, true),
    stage('fast', 'misformal', '形式化错误报告', '有人报告某条命题写错了：AI 不看报告、独立复审这一条', misformal.map((c) => fromClaim(c)), misformalAll.length, limits.misformal, true),
    stage('fast', 'screen', '判断推荐论文', '别人推荐的论文：能不能用 Lean 审计，能的进审计池', screen.map(fromProposal), screenAll.length, limits.screen, true),
  ]
  const slow: TodoStage[] = [
    stage('slow', 'cover', '补清点覆盖率', '早期的形式化，补清点论文里哪些结论没编码', cover.map(fromForm), coverAll.length, limits.cover),
    stage('slow', 'main', '补标主定理', '清点过的形式化，补标哪条是论文的主定理（算分要用）',
      main.map((f) => ({ ...fromForm(f), label: `${((f.coverage || {}).results || []).length} 条结论` })), mainAll.length, limits.main),
    ...(peerSecond ? [] : [{ ...stage('slow', 'hunt', '冻结命题找反例', '已冻结、还没人证明或证伪的命题，AI 试着证伪', hunt.map((c) => fromClaim(c)), hunt.length + huntExhausted, limits.hunt),
      holds: huntHolds.length }]),
    secondStage,
  ]

  const lane = (key: LaneKey, label: string, what: string, stages: TodoStage[]): TodoLane => {
    const rs = laneRows(key)
    return {
      key, label, what, stages,
      total: stages.reduce((a, s) => a + s.items.length, 0),
      rounds: Math.max(0, ...stages.map((s) => s.rounds)),
      minutesPerRound: avg(rs.filter((r) => typeof r.seconds === 'number').map((r) => (r.seconds as number) / 60)),
      costPerRound: avg(rs.filter((r) => typeof r.cost === 'number').map((r) => r.cost as number)),
    }
  }
  const lanes = [
    lane('fast', '审核与反馈', '提交审核、自动复核、错误报告与推荐初筛', fast),
    lane('slow', 'Lean 编译', '清点结论、查找反例与独立重写', slow),
  ]
  const busy = lanes.filter((l) => l.rounds > 0)
  const cost = !busy.length || busy.some((l) => l.costPerRound == null) ? null : busy.reduce((a, l) => a + l.rounds * (l.costPerRound as number), 0)

  const latestByLane = new Map<string, AiUsageRow>()
  rows.forEach((r) => latestByLane.set(r.lane || 'all', r))
  const authErrors: AiAuthError[] = []
  const seenAuth = new Set<string>()
  for (const [laneKey, r] of latestByLane.entries()) {
    for (const [provider, err] of Object.entries(r.auth_errors || {})) {
      if (!seenAuth.has(provider)) {
        seenAuth.add(provider)
        authErrors.push({ provider, error: String(err), lane: laneKey, at: r.at })
      }
    }
  }

  return {
    lanes,
    stages: [...fast, ...slow],
    total: lanes.reduce((a, l) => a + l.total, 0),
    cost,
    remaining: bill ? Math.max(0, (bill.total as number) - (bill.used as number)) : null,
    lastRound: last?.at || null,
    drain,
    rewrites,
    legacy: queued.filter(legacy).length,
    authErrors,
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
