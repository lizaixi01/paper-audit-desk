import { describe, expect, it } from 'vitest'
import { bountyOf, bool, leadRank, num, pct, relTime, term } from '../src/lib/format'

describe('num', () => {
  it('coerces JSON strings and rejects junk', () => {
    expect(num('111')).toBe(111)
    expect(num('')).toBe(0)
    expect(num(null)).toBe(0)
    expect(num('x')).toBe(0)
  })
})

describe('bool', () => {
  it('accepts the string booleans used by data/*.json', () => {
    expect(bool('True')).toBe(true)
    expect(bool(true)).toBe(true)
    expect(bool('False')).toBe(false)
    expect(bool(null)).toBe(false)
  })
})

describe('term', () => {
  it('trims, lowercases and strips a leading @', () => {
    expect(term('  @Alice ')).toBe('alice')
  })
})

describe('bountyOf', () => {
  it('is √citations ÷ 3 between 1 and 20, like tools/ci.py fame', () => {
    expect(bountyOf(100)).toBe(3.3)
    expect(bountyOf('1000')).toBe(10.5)
    expect(bountyOf(50)).toBe(2.4)
    expect(bountyOf(9)).toBe(1)
    expect(bountyOf(null)).toBe(1)
    expect(bountyOf(1e6)).toBe(20)
    expect(bountyOf(3, true)).toBe(20)
  })
})

describe('pct', () => {
  it('formats progress with one decimal', () => {
    expect(pct(1, 3)).toBe('33.3%')
    expect(pct(0, 0)).toBe('0%')
  })
})

describe('leadRank', () => {
  it('ranks substantive leads first', () => {
    expect(leadRank({ leads: [{ severity: '实质性' }] })).toBe(0)
    expect(leadRank({ leads: [{ severity: '轻微' }] })).toBe(1)
    expect(leadRank({})).toBe(2)
  })
})

describe('relTime', () => {
  const now = Date.parse('2026-12-11T12:00:00Z')
  const ago = (ms: number) => new Date(now - ms).toISOString()

  it('covers just now, minutes, hours and days', () => {
    expect(relTime(ago(30_000), now)).toBe('刚刚')
    expect(relTime(ago(5 * 60_000), now)).toBe('5 分钟前')
    expect(relTime(ago(3 * 3_600_000), now)).toBe('3 小时前')
    expect(relTime(ago(2 * 86_400_000), now)).toBe('2 天前')
  })

  it('rounds down at unit boundaries', () => {
    expect(relTime(ago(59_000), now)).toBe('刚刚')
    expect(relTime(ago(60_000), now)).toBe('1 分钟前')
    expect(relTime(ago(59 * 60_000), now)).toBe('59 分钟前')
    expect(relTime(ago(60 * 60_000), now)).toBe('1 小时前')
    expect(relTime(ago(24 * 3_600_000), now)).toBe('1 天前')
  })

  it('falls back to a date after 30 days and handles missing/future values', () => {
    expect(relTime(ago(30 * 86_400_000), now)).toBe('30 天前')
    expect(relTime(ago(31 * 86_400_000), now)).toBe('2026-11-10')
    expect(relTime(ago(-60_000), now)).toBe('刚刚')
    expect(relTime('', now)).toBe('—')
    expect(relTime('not-a-date', now)).toBe('—')
  })
})

