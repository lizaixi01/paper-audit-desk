import type { ActivityData, Finding, LeanCredit, Overview, Task } from './types'
import { DAY, cnToday, mondayIndex, ymd } from './activity'
import { num, roundScore, str, term } from './format'
import { AI_USER } from './owners'

/**
 * 公告栏弹窗的三块内容，全部从已有数据推出来，不新增口径：
 * - 赏金猎人：lean_credits 里本台流程（source=desk）的得分，只看带醒目标签（tasks.spotlight：知名作者、里程碑）的论文。
 * - 得分王：activity.json 按天的得分，按北京时间自然周（周一起）合计，和用户页热力图、贡献榜本月榜同一份数据。
 * - 实质性问题：overview.found 加 overview.sections.early（都是后端算的），和 stats.problemStages 的 total 是同一批论文。
 */

/**
 * 算「论文上的结果」的动作和弹窗里的短名。复核、指出形式化写错是对别人形式化做的事，不算。
 * problem_misprint 是基础分（笔误、轻微或还没定性），不能写成「找到问题」。
 */
const KIND_SHORT: Record<string, string> = {
  audit: '审计贡献',
  main: '证出主定理',
  problem: '找到问题',
  problem_misprint: '笔误、轻微或待定性（基础分）',
}
const KIND_ORDER = Object.keys(KIND_SHORT)

/** 弹窗切到英文时的短名（键是 KIND_SHORT 的中文短名）。 */
export const KIND_SHORT_EN: Record<string, string> = {
  审计贡献: 'audit contribution',
  证出主定理: 'proved the main theorem',
  找到问题: 'found a problem',
  '笔误、轻微或待定性（基础分）': 'typo, minor or unclassified (base points)',
}

export interface Hunter {
  user: string
  paper: string
  title: string
  spotlight: string
  citations: number
  /** 这个人在这篇论文上拿到的分（各项相加，保留两位小数）。 */
  points: number
  /** 拿分的动作短名，按 KIND_SHORT 的顺序。 */
  kinds: string[]
}

/** 谁在带标签的论文上拿了分：一人一篇一行，按分数降序（同分按引用数、论文号）。 */
export function hunters(credits: readonly LeanCredit[] | null | undefined, tasks: readonly Task[] | null | undefined,
                        limit = 4): Hunter[] {
  const tagged = new Map<string, Task>()
  for (const task of tasks || []) if (str(task.spotlight).trim()) tagged.set(task.id, task)
  const rows = new Map<string, Hunter & { seen: Set<string> }>()
  for (const credit of credits || []) {
    const task = tagged.get(str(credit.paper))
    const points = num(credit.points)
    const kind = term(credit.kind)
    if (!task || points <= 0 || term(credit.source) !== 'desk' || !credit.user || term(credit.user) === AI_USER) continue
    if (!(kind in KIND_SHORT)) continue
    const key = term(credit.user) + '\n' + task.id
    let row = rows.get(key)
    if (!row) {
      row = {
        user: credit.user, paper: task.id, title: str(task.title), spotlight: str(task.spotlight).trim(),
        citations: num(task.citations), points: 0, kinds: [], seen: new Set(),
      }
      rows.set(key, row)
    }
    row.points += points
    row.seen.add(kind)
  }
  return [...rows.values()]
    .map(({ seen, ...row }) => ({
      ...row,
      points: roundScore(row.points),
      kinds: KIND_ORDER.filter((k) => seen.has(k)).map((k) => KIND_SHORT[k]),
    }))
    .sort((a, b) => b.points - a.points || b.citations - a.citations || a.paper.localeCompare(b.paper)
      || a.user.localeCompare(b.user))
    .slice(0, limit)
}

export interface WeekTop {
  /** 本周还没人得分（比如周一凌晨）时退回上周。 */
  label: '本周' | '上周'
  /** 起止日期 YYYY-MM-DD（北京时间，含两端）。 */
  from: string
  to: string
  rows: Array<{ user: string; points: number }>
}

/** 进站时的公告可能早于个人页刚取到的每日得分。两份都是北京时间，取较新的一整份，不能拼加。 */
export function latestActivity(bulletin?: ActivityData, daily?: ActivityData) {
  return daily?.users && (daily.updated ?? '') > (bulletin?.updated ?? '') ? daily : bulletin
}

/** 北京时间自然周（周一起）的得分前几名；本周和上周都没人得分时返回 null。 */
export function weeklyTop(activity: ActivityData | null | undefined, now: number = Date.now(), limit = 3): WeekTop | null {
  const today = cnToday(now)
  const monday = today - mondayIndex(today) * DAY
  const spans: Array<[WeekTop['label'], number, number]> = [['本周', monday, today], ['上周', monday - 7 * DAY, monday - DAY]]
  for (const [label, start, end] of spans) {
    const from = ymd(start)
    const to = ymd(end)
    const rows: WeekTop['rows'] = []
    for (const [user, days] of Object.entries(activity?.users || {})) {
      if (term(user) === AI_USER) continue
      let sum = 0
      for (const [date, value] of Object.entries(days || {})) if (date >= from && date <= to) sum += Math.max(0, num(value))
      const points = roundScore(sum)
      if (points > 0) rows.push({ user, points })
    }
    if (!rows.length) continue
    rows.sort((a, b) => b.points - a.points || a.user.localeCompare(b.user))
    return { label, from, to, rows: rows.slice(0, limit) }
  }
  return null
}

export interface ProblemRow {
  paper: string
  title: string
  /** published 已公示 · pending 等 AI 复核 · early 早期结果（AI4math，没走本台两版等价）。 */
  stage: 'published' | 'pending' | 'early'
  /** 实质性那条结论的名字（Theorem 5.2 之类）；没有时为空串。 */
  label: string
  /** 找到这条实质性结论的人（按 lean_credits 的 ref 对上的）；对不上时为空，页面只显示论文号。 */
  users: string[]
}

const STAGE_ORDER: Record<ProblemRow['stage'], number> = { published: 0, pending: 1, early: 2 }

/**
 * 找到实质性问题的论文，和首页、看板的「找到问题」同一批（overview.found ∪ 早期结果）。
 * 排序：已公示（新的在前）→ 等 AI 复核 → 早期结果。
 */
export function problemRows(overview: Overview | null | undefined, findings: readonly Finding[] | null | undefined,
                            credits: readonly LeanCredit[] | null | undefined, tasks: readonly Task[] | null | undefined,
): ProblemRow[] {
  const titles = new Map((tasks || []).map((t) => [t.id, str(t.title)]))
  const best = new Map<string, Finding>()
  for (const f of findings || []) {
    const old = best.get(f.paper)
    const sub = str(f.sev) === '实质性'
    if (!old || (sub && str(old.sev) !== '实质性')) best.set(f.paper, f)
  }
  // 学术信用：只认对得上这条结论的那笔分，对不上就不列人。
  // - 本台流程：lean_credits 里 kind=problem 且 ref 和这条结论相同的；接力找到反例时后端按 80/20 分给
  //   找到的人和原形式化者（tools/lean_desk.py），这里只列分最高的，也就是找到的人。
  // - 早期结果：AI4math 流水线的 refute 分，按论文对。
  // 同一篇上别的命题的笔误基础分（problem_misprint）不算。
  const usersOf = (paper: string, finding?: Finding): string[] => {
    if (!finding || str(finding.sev) !== '实质性') return []
    const early = str(finding.source) !== 'desk'
    const hits = (credits || []).filter((c) => str(c.paper) === paper && num(c.points) > 0 && !!c.user
      && term(c.user) !== AI_USER
      && (early ? term(c.kind) === 'refute' && term(c.source) === 'ai4math'
        : term(c.kind) === 'problem' && !!finding.ref && str(c.ref) === str(finding.ref)))
    const top = Math.max(0, ...hits.map((c) => num(c.points)))
    const users: string[] = []
    for (const c of hits) {
      if (!early && num(c.points) < top) continue
      if (!users.some((u) => term(u) === term(c.user))) users.push(c.user)
    }
    return users
  }
  const row = (paper: string, stage: ProblemRow['stage']): ProblemRow & { at: string } => {
    const f = best.get(paper)
    return {
      paper, stage,
      title: str(f?.paper_title || titles.get(paper)),
      label: f && str(f.sev) === '实质性' ? str(f.title) : '',
      users: usersOf(paper, f),
      at: str(f?.at),
    }
  }
  const found = overview?.found || []
  const seen = new Set(found.map((f) => String(f.paper)))
  const rows = [
    ...found.map((f) => row(String(f.paper), f.stage === 'pending' ? 'pending' : 'published')),
    // 早期结果的论文由后端列出（overview.sections.early），前端不再自己推。
    ...[...new Set((overview?.sections?.early || []).map(String))].filter((p) => !seen.has(p)).map((p) => row(p, 'early')),
  ]
  rows.sort((a, b) => STAGE_ORDER[a.stage] - STAGE_ORDER[b.stage] || b.at.localeCompare(a.at) || a.paper.localeCompare(b.paper))
  return rows.map(({ at: _at, ...r }) => r)
}

/* ── 「不再提醒」与每次访问只弹一次 ───────────────────────── */

/** localStorage：'1' = 用户勾了「不再提醒」。 */
export const BULLETIN_OFF = 'desk.bulletin.off'
/** sessionStorage：'1' = 这次访问已经弹过（刷新、站内跳转不再弹）。 */
export const BULLETIN_SEEN = 'desk.bulletin.seen'

type Store = Pick<Storage, 'getItem' | 'setItem' | 'removeItem'>

const read = (store: Store | undefined, key: string): string => {
  try { return store?.getItem(key) || '' } catch { return '' }
}

export const bulletinMuted = (local?: Store): boolean => read(local, BULLETIN_OFF) === '1'

/** 存储能不能用：禁用时「不再提醒」记不住，带烟花反复弹太打扰，所以干脆不自动弹。 */
const usable = (store: Store | undefined): boolean => {
  try { store?.getItem(BULLETIN_OFF); return !!store } catch { return false }
}

/** 进站要不要自动弹：没勾「不再提醒」，且这次访问还没弹过。存储被禁用时不自动弹（顶栏按钮仍能打开）。 */
export const bulletinDue = (local?: Store, session?: Store): boolean =>
  usable(local) && usable(session) && !bulletinMuted(local) && read(session, BULLETIN_SEEN) !== '1'

export function markBulletinSeen(session?: Store): void {
  try { session?.setItem(BULLETIN_SEEN, '1') } catch { /* 存储不可用：这次访问可能再弹一次 */ }
}

export function setBulletinMuted(muted: boolean, local?: Store): void {
  try {
    if (muted) local?.setItem(BULLETIN_OFF, '1')
    else local?.removeItem(BULLETIN_OFF)
  } catch { /* 存储不可用：选择只在这一次有效 */ }
}
