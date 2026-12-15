import { describe, expect, it } from 'vitest'
import { getLang, setLang } from '../src/lib/i18n'

describe('i18n', () => {
  it('默认中文；没有 window / localStorage 时切换也不报错', () => {
    expect(getLang()).toBe('zh')
    setLang('en')
    expect(getLang()).toBe('en')
    setLang('zh')
    expect(getLang()).toBe('zh')
  })
})
