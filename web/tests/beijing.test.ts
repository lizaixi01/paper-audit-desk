import { expect, it } from 'vitest'
import { beijingTime, remaining } from '../src/lib/beijing'
import { fmtDate } from '../src/lib/format'

it('跨日和跨年只转换一次', () => {
  expect(beijingTime('2026-12-20T18:44:00Z')).toBe('2026-12-21 02:44')
  expect(beijingTime('2026-12-21T02:44:00+08:00')).toBe('2026-12-21 02:44')
  expect(beijingTime('2026-12-21 02:44')).toBe('2026-12-21 02:44')
  expect(fmtDate('2026-12-31T16:00:00Z')).toBe('2027-01-01')
  expect(fmtDate('2026-12-31')).toBe('2026-12-31')
})

it('倒计时按真实时间差更新，到期不显示负数', () => {
  expect(remaining(3601000, 0)).toBe('剩余 1 小时 0 分 1 秒')
  expect(remaining(3601000, 3600999)).toBe('剩余 1 秒')
  expect(remaining(3601000, 3601000)).toBe('已到期')
  expect(remaining(3601000, 3602000)).toBe('已到期')
})
