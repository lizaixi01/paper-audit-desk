import { describe, expect, it } from 'vitest'
import {
  cnDate,
  cnToday,
  filterPeople,
  findPerson,
  heatCells,
  heatLevel,
  mondayIndex,
  monthLabels,
  peopleOf,
  ymd,
} from '../src/lib/activity'

/** 北京时间 2026-12-11 周五中午。 */
const NOW = Date.parse('2026-12-11T12:00:00+08:00')

describe('cnToday', () => {
  it('取北京时间的日历日，不受本机时区影响', () => {
    expect(cnToday(Date.parse('2026-12-11T15:59:00Z'))).toBe(Date.UTC(2026, 11, 11)) // 北京 23:59
    expect(cnToday(Date.parse('2026-12-11T16:00:00Z'))).toBe(Date.UTC(2026, 11, 12)) // 北京次日 00:00
    expect(cnToday(Date.parse('2026-12-11T08:30:00+08:00'))).toBe(Date.UTC(2026, 11, 11))
    expect(ymd(cnToday(Date.parse('2026-12-31T16:00:00Z')))).toBe('2027-01-01') // 跨年
  })

  it('返回当天 0 点，便于逐日加减', () => {
    const t = cnToday(NOW)
    expect(ymd(t)).toBe('2026-12-11')
    expect(cnDate(t)).toBe('2026年12月11日')
    expect(mondayIndex(t)).toBe(4) // 周五，周一 = 0
  })
})

describe('heatLevel', () => {
  it('0 分是空档，最高分是第 4 档', () => {
    expect(heatLevel(0, 485)).toBe(0)
    expect(heatLevel(485, 485)).toBe(4)
    expect(heatLevel(1, 1)).toBe(4)
  })

  it('对数刻度：小分不会被大日子压成最浅一档', () => {
    expect(heatLevel(1, 485)).toBe(1)
    expect(heatLevel(5, 485)).toBe(2) // 线性刻度会算成 0 档
    expect(heatLevel(30, 485)).toBe(3)
    expect(heatLevel(124, 485)).toBe(4)
  })

  it('单调不减且落在 0..4', () => {
    let last = 0
    for (let v = 0; v <= 500; v += 1) {
      const level = heatLevel(v, 500)
      expect(level).toBeGreaterThanOrEqual(last)
      expect(level).toBeLessThanOrEqual(4)
      last = level
    }
  })

  it('没有最大分或负分时不算数据', () => {
    expect(heatLevel(5, 0)).toBe(0)
    expect(heatLevel(-3, 10)).toBe(0)
  })
})

describe('heatCells', () => {
  it('最后一格是今天，第一格是 53 周前的周一', () => {
    const { cells } = heatCells({}, NOW)
    expect(cells.length).toBe(4 + 52 * 7 + 1) // 周五 + 52 整周 + 今天
    expect(Math.ceil(cells.length / 7)).toBe(53)
    expect(new Date(cells[0].t).getUTCDay()).toBe(1) // 周一在最上
    expect(cells[0].dow).toBe(0)
    expect(cells[cells.length - 1].date).toBe('2026-12-11')
    expect(cells[cells.length - 1].dow).toBe(4) // 周五在最后一列第 5 行
    expect(cells[cells.length - 1].t - cells[0].t).toBe((cells.length - 1) * 86_400_000)
  })

  it('合计、得分天数与单日最高按整个窗口统计', () => {
    const heat = heatCells({ '2026-12-11': 5, '2026-12-10': 30, '2025-01-01': 999 }, NOW)
    expect(heat.total).toBe(35) // 2025-01-01 在窗口外
    expect(heat.activeDays).toBe(2)
    expect(heat.max).toBe(30)
    expect(heat.cells.find((c) => c.date === '2026-12-11')?.level).toBe(3)
    expect(heat.cells.find((c) => c.date === '2026-12-10')?.level).toBe(4)
  })

  it('格子带提示文案，分数可带小数', () => {
    const heat = heatCells({ '2026-12-11': 0.5 }, NOW)
    const cell = heat.cells[heat.cells.length - 1]
    expect(cell.label).toBe('2026年12月11日 周五：得 0.5 分')
    expect(heat.cells[heat.cells.length - 2].label).toBe('2026年12月10日 周四：没有得分')
  })

  it('空数据不出现负数或 NaN 的等级', () => {
    for (const empty of [{}, null, undefined]) {
      const heat = heatCells(empty, NOW)
      expect(heat.total).toBe(0)
      expect(heat.activeDays).toBe(0)
      expect(heat.max).toBe(0)
      expect(heat.cells.every((c) => c.level === 0)).toBe(true)
    }
  })

  it('接受 JSON 里的字符串分值，忽略 0 与非法值', () => {
    const heat = heatCells({ '2026-12-11': '12', '2026-12-10': 0, '2026-12-09': 'x' }, NOW)
    expect(heat.total).toBe(12)
    expect(heat.activeDays).toBe(1)
  })
})

describe('monthLabels', () => {
  const fakeCells = (len: number) => Array.from({ length: len }, () => ({ t: Date.UTC(2026, 0, 15) }))

  it('某月 1 日落在哪一列就标哪一列，列距不足 3 不重复标', () => {
    const cells = fakeCells(63)
    cells[0] = { t: Date.UTC(2026, 0, 1) } // 第 0 列 · 1月
    cells[21] = { t: Date.UTC(2026, 1, 1) } // 第 3 列 · 2月
    cells[35] = { t: Date.UTC(2026, 2, 1) } // 第 5 列，与上一个标签只隔 2 列，不标
    cells[56] = { t: Date.UTC(2026, 3, 1) } // 第 8 列 · 4月
    expect(monthLabels(cells)).toEqual([
      { col: 0, label: '1月' },
      { col: 3, label: '2月' },
      { col: 8, label: '4月' },
    ])
  })

  it('开头残月太窄就不标', () => {
    const cells = fakeCells(28)
    cells[0] = { t: Date.UTC(2026, 0, 20) }
    expect(monthLabels(cells)).toEqual([])
  })

  it('第一列是月初前七天时照标', () => {
    const cells = fakeCells(14)
    cells[0] = { t: Date.UTC(2026, 0, 5) }
    expect(monthLabels(cells)).toEqual([{ col: 0, label: '1月' }])
  })

  it('空列表不标', () => {
    expect(monthLabels([])).toEqual([])
  })

  it('真实年份的标签列距都不小于 3', () => {
    const { months } = heatCells({}, NOW)
    expect(months.length).toBeGreaterThanOrEqual(11)
    for (let i = 1; i < months.length; i += 1) {
      expect(months[i].col - months[i - 1].col).toBeGreaterThanOrEqual(3)
      expect(months[i].label).toMatch(/^\d{1,2}月$/)
    }
  })
})

describe('peopleOf', () => {
  const activity = {
    updated: '2026-12-11 19:35',
    users: {
      bob: { '2026-12-10': 10, '2026-12-11': 5 },
      Alice: { '2026-12-11': '20' },
    },
  }

  it('把 activity 与贡献榜并起来，按总分降序、同分按用户名', () => {
    const people = peopleOf(activity, [{ user: 'bob', points: 999 }, { user: 'carol' }, { user: 'Alice', points: 20 }])
    expect(people.map((p) => p.user)).toEqual(['Alice', 'bob', 'carol'])
    expect(people[0]).toMatchObject({ total: 20, daysScored: 1 })
    expect(people[1].days).toEqual({ '2026-12-10': 10, '2026-12-11': 5 })
  })

  it('同分按用户名排', () => {
    const people = peopleOf({ users: { zed: { '2026-12-11': 5 }, amy: { '2026-12-11': 5 } } }, [])
    expect(people.map((p) => p.user)).toEqual(['amy', 'zed'])
  })

  it('正在领论文、还没得分的人也在列表里（与首页「参与者」同口径）', () => {
    const claims = {
      '1302.0569': { user: 'newbie', status: 'claimed' },
      '1501.00001': { user: 'BOB', status: 'claimed' },
      '1501.00002': { user: 'gone', status: 'expired' },
    }
    const people = peopleOf(activity, [{ user: 'bob', points: 15 }], claims)
    expect(people.map((p) => p.user)).toEqual(['Alice', 'bob', 'newbie'])
    expect(people[2]).toMatchObject({ total: 0, daysScored: 0 })
  })

  it('数据缺失时返回空列表', () => {
    expect(peopleOf(null, null)).toEqual([])
    expect(peopleOf(null, null, null)).toEqual([])
    expect(peopleOf({}, [])).toEqual([])
    expect(peopleOf({ users: { bob: { '2026-12-11': 0 } } }, [])[0].daysScored).toBe(0)
  })
})

describe('findPerson / filterPeople', () => {
  const people = peopleOf({ users: { alice: { '2026-12-11': 8 }, Bob: { '2026-12-11': 3 } } }, [])

  it('按用户名找人不区分大小写，接受 @ 前缀', () => {
    expect(findPerson(people, 'BOB')?.user).toBe('Bob')
    expect(findPerson(people, '@alice')?.user).toBe('alice')
    expect(findPerson(people, 'nobody')).toBeUndefined()
    expect(findPerson(people, '')).toBeUndefined()
    expect(findPerson(people, null)).toBeUndefined()
  })

  it('搜索时小写、去 @，空查询返回全部', () => {
    expect(filterPeople(people, 'ALI').map((p) => p.user)).toEqual(['alice'])
    expect(filterPeople(people, '@bob').map((p) => p.user)).toEqual(['Bob'])
    expect(filterPeople(people, '   ')).toHaveLength(2)
    expect(filterPeople(people, 'zzz')).toEqual([])
  })
})
