import { describe, expect, it } from 'vitest'
import {
  backdropOpacity,
  DISMISS_DISTANCE,
  DISMISS_VELOCITY,
  dismissProgress,
  resistance,
  RUBBER_BAND,
  shouldDismiss,
  trackOffset,
} from '../src/lib/drag'

describe('resistance', () => {
  it('follows positive drags 1:1', () => {
    expect(resistance(0)).toBe(0)
    expect(resistance(40)).toBe(40)
    expect(resistance(300)).toBe(300)
  })

  it('damps negative drags to the rubber-band factor', () => {
    expect(RUBBER_BAND).toBe(0.35)
    expect(resistance(-40)).toBeCloseTo(-14)
    expect(resistance(-300)).toBeCloseTo(-105)
  })
})

describe('shouldDismiss', () => {
  it('uses a strict distance threshold of 120px', () => {
    expect(DISMISS_DISTANCE).toBe(120)
    expect(shouldDismiss({ dy: 0, velocity: 0 })).toBe(false)
    expect(shouldDismiss({ dy: 120, velocity: 0 })).toBe(false)
    expect(shouldDismiss({ dy: 120.5, velocity: 0 })).toBe(true)
  })

  it('uses a strict 0.55 px/ms velocity threshold', () => {
    expect(DISMISS_VELOCITY).toBe(0.55)
    expect(shouldDismiss({ dy: 60, velocity: 0.54 })).toBe(false)
    expect(shouldDismiss({ dy: 60, velocity: 0.55 })).toBe(false)
    expect(shouldDismiss({ dy: 60, velocity: 0.56 })).toBe(true)
  })

  it('never dismisses on negative (upward) displacement', () => {
    expect(shouldDismiss({ dy: -20, velocity: 2 })).toBe(false)
    expect(shouldDismiss({ dy: -200, velocity: 3 })).toBe(false)
  })

  it('lets the distance threshold win over a reversing velocity', () => {
    expect(shouldDismiss({ dy: 400, velocity: -8 })).toBe(true)
  })

  it('rejects non-finite input', () => {
    expect(shouldDismiss({ dy: Number.NaN, velocity: 1 })).toBe(false)
    expect(shouldDismiss({ dy: 200, velocity: Number.POSITIVE_INFINITY })).toBe(false)
  })
})

describe('dismissProgress', () => {
  it('clamps between 0 and 1', () => {
    expect(dismissProgress(0, 900)).toBe(0)
    expect(dismissProgress(450, 900)).toBe(0.5)
    expect(dismissProgress(900, 900)).toBe(1)
    expect(dismissProgress(1200, 900)).toBe(1)
    expect(dismissProgress(-10, 900)).toBe(0)
  })

  it('returns 0 for a missing travel distance', () => {
    expect(dismissProgress(100, 0)).toBe(0)
    expect(dismissProgress(100, -5)).toBe(0)
    expect(dismissProgress(Number.NaN, 900)).toBe(0)
  })
})

describe('backdropOpacity', () => {
  it('stays 1 at rest and fades to 0.1 at full travel', () => {
    expect(backdropOpacity(0, 900)).toBe(1)
    expect(backdropOpacity(450, 900)).toBeCloseTo(0.55)
    expect(backdropOpacity(900, 900)).toBeCloseTo(0.1)
    expect(backdropOpacity(2000, 900)).toBeCloseTo(0.1)
  })

  it('ignores negative displacement and zero travel', () => {
    expect(backdropOpacity(-30, 900)).toBe(1)
    expect(backdropOpacity(120, 0)).toBe(1)
  })
})

describe('trackOffset', () => {
  it('tracks 1:1 from rest until crossing into the rubber band', () => {
    expect(trackOffset(0, 50)).toBe(50)
    expect(trackOffset(30, 20)).toBe(50)
    expect(trackOffset(30, -50)).toBeCloseTo(-7)
    expect(trackOffset(0, -50)).toBeCloseTo(-17.5)
  })

  it('returns 1:1 when reversing out of the rubber band', () => {
    expect(trackOffset(-20, 10)).toBe(-10)
    expect(trackOffset(-20, 40)).toBe(20)
    expect(trackOffset(-20, -10)).toBeCloseTo(-23.5)
  })
})
