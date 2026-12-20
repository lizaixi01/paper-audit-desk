import type { ActivityData, Claim, LeaderboardEntry, Num, ProgressData, Proposal, LeanCredit } from './types'
import { num, term } from './format'

/**
 * 用户页的纯函数：北京时间的日期、贡献热力图、用户列表排序与搜索。
 * 日期与热力图都能注入 now，测试不依赖本机时区与当前时间。
 */

export const DAY = 86_400_000

export const WEEKDAYS = ['周一', '周二', '周三', '周四', '周五', '周六', '周日']

/** 热力图的一格。 */
export interface HeatCell {
  /** 北京时间当天 0 点的 UTC 毫秒（日期运算全走 UTC，避开本机时区）。 */
  t: number
  /** YYYY-MM-DD，与 data/activity.json 的键一致。 */
  date: string
  v: number
  level: number
  /** 周一 = 0，与热力图从上到下的行序一致。 */
  dow: number
  /** 悬停/点击/聚焦时显示的提示文案。 */
  label: string
}

/** 月份标签：落在热力图的第 col 列（0 起）。 */
export interface MonthLabel {
  col: number
  label: string
}

export interface HeatModel {
  cells: HeatCell[]
  months: MonthLabel[]
  total: number
  activeDays: number
  max: number
}

/** 一个参与者：activity 里按天的得分，加上贡献榜上的名字。 */
export interface Person {
  user: string
  /** 只保留有分数的日期，值是数字。 */
  days: Record<string, number>
  /** days 之和，与热力图同口径。 */
  total: number
  /** 有分数的天数（不限过去一年）。 */
  daysScored: number
}

/** 两位小数封顶：笔误按十分之一，单日得分可能是 0.5。 */
export const fmtScore = (v: number): string => String(Math.round(v * 100) / 100)

/** 北京时间的「今天」：先加 8 小时再取 UTC 日期，避开本机时区。 */
export const cnToday = (now: number = Date.now()): number => {
  const t = new Date(now + 8 * 3_600_000)
  return Date.UTC(t.getUTCFullYear(), t.getUTCMonth(), t.getUTCDate())
}

export const ymd = (t: number): string => new Date(t).toISOString().slice(0, 10)

/** 2026年12月11日 —— 热力图提示里的日期写法。 */
export const cnDate = (t: number): string => {
  const d = new Date(t)
  return d.getUTCFullYear() + '年' + (d.getUTCMonth() + 1) + '月' + d.getUTCDate() + '日'
}

/** 周一 = 0。 */
export const mondayIndex = (t: number): number => (new Date(t).getUTCDay() + 6) % 7

/**
 * 对数刻度：几百分的大日子不会把几分的日子压成最浅一档。
 * 0 分是空档；有分至少第 1 档，最高第 4 档。
 */
export function heatLevel(v: number, max: number): number {
  if (!(v > 0) || !(max > 0)) return 0
  return Math.max(1, Math.min(4, Math.ceil((4 * Math.log1p(v)) / Math.log1p(max))))
}

/**
 * 月份标签：某月 1 日落在哪一列就标哪一列。
 * 列距不足 3 不重复标（标签比格子宽，挤在一起会叠字）；开头那段残月太窄也不标。
 */
export function monthLabels(cells: readonly { t: number }[]): MonthLabel[] {
  const months: MonthLabel[] = []
  cells.forEach((cell, i) => {
    const d = new Date(cell.t)
    const day = d.getUTCDate()
    if (day !== 1 && i !== 0) return
    if (i === 0 && day > 7) return
    const col = Math.floor(i / 7)
    if (months.length && col - months[months.length - 1].col < 3) return
    months.push({ col, label: d.getUTCMonth() + 1 + '月' })
  })
  return months
}

/**
 * 过去约 53 周（最后一列是本周，周一在最上）的格子。
 * 每列一周，第一列是本窗口的周一；最后一格是北京时间的今天。
 */
export function heatCells(days: Record<string, Num> | null | undefined, now: number = Date.now()): HeatModel {
  const today = cnToday(now)
  const dow = mondayIndex(today)
  const start = today - (dow + 52 * 7) * DAY

  const cells: HeatCell[] = []
  let total = 0
  let activeDays = 0
  let max = 0
  for (let t = start; t <= today; t += DAY) {
    const date = ymd(t)
    const v = num(days?.[date])
    if (v > max) max = v
    if (v > 0) activeDays += 1
    total += v
    cells.push({ t, date, v, level: 0, dow: mondayIndex(t), label: '' })
  }

  // 等级要用整个窗口的最高分，所以读完全部格子再算。
  for (const cell of cells) {
    cell.level = heatLevel(cell.v, max)
    cell.label =
      cnDate(cell.t) + ' ' + WEEKDAYS[cell.dow] + '：' + (cell.v > 0 ? '得 ' + fmtScore(cell.v) + ' 分' : '没有得分')
  }
  return { cells, months: monthLabels(cells), total, activeDays, max }
}

/**
 * 用户页也收录还没得分的推荐者和复核者。
 * 按总分降序，同分按用户名；0 分的人总分也是 0，仍在列表里。
 */
export function peopleOf(
  activity?: ActivityData | null,
  board?: readonly LeaderboardEntry[] | null,
  claims?: Record<string, Claim> | null,
  proposals?: Proposal[] | null,
  progress?: ProgressData | null,
  credits?: LeanCredit[] | null,
): Person[] {
  const names = new Map<string, string>()
  const add = (user?: string) => {
    const key = term(user)
    if (user && key && !names.has(key)) names.set(key, user)
  }
  for (const user of Object.keys(activity?.users || {})) names.set(term(user), user)
  for (const entry of board || []) add(entry.user)
  for (const c of Object.values(claims || {})) if (c && c.status === 'claimed') add(c.user)

  for (const p of proposals || []) add(p.user)
  for (const p of Object.values(progress?.users || {})) add(p.user)
  for (const c of credits || []) if (c.kind === 'recommend') add(c.user)

  const people: Person[] = []
  for (const user of names.values()) {
    const days: Record<string, number> = {}
    let total = 0
    let daysScored = 0
    for (const [date, value] of Object.entries(activity?.users?.[user] || {})) {
      const v = num(value)
      if (v <= 0) continue
      days[date] = v
      total += v
      daysScored += 1
    }
    people.push({ user, days, total, daysScored })
  }
  return people.sort((a, b) => b.total - a.total || a.user.localeCompare(b.user))
}

export function findPerson(people: readonly Person[], user?: string | null): Person | undefined {
  const key = term(user)
  return key ? people.find((p) => term(p.user) === key) : undefined
}

/** 用户选择器的过滤：小写、去 @，空查询返回全部。 */
export function filterPeople(people: readonly Person[], query: string): Person[] {
  const q = term(query)
  return q ? people.filter((p) => term(p.user).includes(q)) : people.slice()
}
