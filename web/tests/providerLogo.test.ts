import { readFileSync, readdirSync } from 'node:fs'
import { resolve } from 'node:path'
import { describe, expect, it } from 'vitest'
import { providerLogo, providerSlug } from '../src/lib/providerLogos'

const ROOT = resolve(import.meta.dirname, '..', '..')

/** tools/agents.py 里 PROVIDERS 的名字，按出现顺序。 */
const providers = (): string[] => {
  const src = readFileSync(resolve(ROOT, 'tools/agents.py'), 'utf8')
  const block = src.slice(src.indexOf('PROVIDERS = ['), src.indexOf('\n]', src.indexOf('PROVIDERS = [')))
  return [...block.matchAll(/\('([^']+)',\s*r'/g)].map((m) => m[1])
}

describe('ProviderLogo', () => {
  it('每个开发方都有 Logo', () => {
    const names = providers()
    expect(names.length).toBeGreaterThan(10)
    expect(names.filter((n) => !providerLogo(n)?.includes('<svg'))).toEqual([])
  })

  it('没有多余的 Logo 文件', () => {
    const slugs = new Set(providers().map(providerSlug))
    const files = readdirSync(resolve(ROOT, 'web/src/assets/providers'))
      .filter((f) => f.endsWith('.svg'))
      .map((f) => f.slice(0, -4))
    expect(files.filter((f) => !slugs.has(f))).toEqual([])
  })

  it('slug 规则', () => {
    expect(providerSlug('Moonshot AI')).toBe('moonshot-ai')
    expect(providerSlug('Z.ai')).toBe('z-ai')
    expect(providerSlug(undefined)).toBe('')
    expect(providerLogo('Nobody')).toBeUndefined()
  })
})
