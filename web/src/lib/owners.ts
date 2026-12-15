import type { ProgressData } from './types'

export const AI_USER = 'desk-ai'

export interface ClaimOwner {
  /** 用户名；'' 是还没人接（等派人复核或等人接力） */
  who: string
  /** 审计台 AI 在处理 */
  ai: boolean
  code: string
  say: string
}

/** 命题现在等谁：只翻译后端 progress.json 的 owners（lean_desk.claim_owner），不自己推导。 */
export function claimOwner(data: Pick<ProgressData, 'owners' | 'owner_says'> | null | undefined, id: string): ClaimOwner | null {
  const o = data?.owners?.[id]
  if (!Array.isArray(o)) return null
  const [who, code] = o
  return { who: String(who || ''), ai: String(who || '').toLowerCase() === AI_USER, code: String(code), say: data?.owner_says?.[code] || String(code) }
}
