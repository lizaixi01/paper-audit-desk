import { describe, expect, it } from 'vitest'
import {
  filterLeanEntries,
  groupClaimsByForm,
  leanClaimNotices,
  leanFileUrl,
  leanFormEntries,
  leanFormNotices,
  leanFormTag,
  leanKpis,
  withLeanDetail,
  leanFromIndex,
  leanStatusTag,
  searchLeanEntries,
} from '../src/lib/lean'
import type { LeanClaim, LeanData, LeanForm } from '../src/lib/types'
import { isLeanDone } from '../src/lib/desk'

const form = (id: string, paper: string, issue: number, extra: Partial<LeanForm> = {}): LeanForm => ({
  id,
  paper,
  issue,
  user: 'alice',
  version: 'v1',
  ...extra,
})

const claim = (id: string, formId: string, status: string, extra: Partial<LeanClaim> = {}): LeanClaim => ({
  id,
  form: formId,
  paper: '1000.0001',
  status,
  label: 'Theorem 1',
  user: 'bob',
  ...extra,
})

function sample(): LeanData {
  return {
    forms: {
      A1: form('A1', '1000.0001', 3),
      A2: form('A2', '1000.0002', 2),
      A3: form('A3', '1000.0003', 1, { all_skipped: true }),
      A4: form('A4', '1000.0004', 0, { all_skipped: 'True' }),
    },
    claims: {
      'A1.claim_10': claim('A1.claim_10', 'A1', 'pending'),
      'A1.claim_1': claim('A1.claim_1', 'A1', 'frozen'),
      'A2.claim_1': claim('A2.claim_1', 'A2', 'proved', { user: 'dave' }),
      'A1.claim_2': claim('A1.claim_2', 'A1', 'frozen'),
      'A1.claim_3': claim('A1.claim_3', 'A1', 'proved'),
      'A1.claim_4': claim('A1.claim_4', 'A1', 'refuted', {
        checked: { user: 'carol' },
        equiv: [{ other: 'A2.claim_1' }],
        view: { equiv: true, confirmed: true, public: true, step: 'done' },
      }),
    },
  }
}

describe('leanKpis', () => {
  it('counts formalised forms and claim statuses', () => {
    expect(leanKpis(sample())).toEqual({ forms: 2, frozen: 2, proved: 2, done: 1 })
  })

  it('handles missing data', () => {
    expect(leanKpis(null)).toEqual({ forms: 0, frozen: 0, proved: 0, done: 0 })
  })
})

describe('leanStatusTag', () => {
  const lean = sample()
  // lean.json / lean_list.json 的形状：view 是对象，代码在 step
  const at = (step: string, extra: Partial<LeanClaim> = {}) =>
    claim('X.claim_1', 'X', 'refuted', { view: { equiv: true, confirmed: step !== '', public: step === 'done', step }, ...extra })

  it('turns the step the backend wrote into a label, whatever the other fields say', () => {
    expect(leanStatusTag(lean.claims!['A1.claim_4'])).toEqual({ label: 'Lean 确认有问题', tone: 'vermilion' })
    // 规则只在后端：这里不看 equiv / judge / reports，只读 step。judge.passed 也不会让它变成已公示
    expect(leanStatusTag(at('gate_wait', { judge: { passed: true } }))).toEqual({ label: 'Lean 确认 · 等自动关卡', tone: 'amber' })
    expect(leanStatusTag(at('gate_review'))).toEqual({ label: 'Lean 确认 · 公示前 AI 复核写法', tone: 'amber' })
    expect(leanStatusTag(at('reported'))).toEqual({ label: 'Lean 确认 · 有异议，已撤下公示', tone: 'amber' })
    expect(leanStatusTag(at('gate_failed'))).toEqual({ label: 'Lean 确认 · 自动关卡没通过', tone: 'neutral' })
    expect(leanStatusTag(at('corrected', { judge: { version: { corrected_in: 'v4' } } }))).toEqual({ label: '已在 v4 改正', tone: 'neutral' })
  })

  it('shows the plain status when the step is empty (not a Lean confirmation)', () => {
    expect(leanStatusTag(at(''))).toEqual({ label: 'Lean 证伪 · 待第二版等价', tone: 'amber' })
    expect(leanStatusTag(claim('X.claim_1', 'X', 'second', { view: '' }))).toEqual({ label: '审计台 AI 第二版 · 只用来证等价', tone: 'neutral' })
    expect(leanStatusTag(claim('X.claim_1', 'X', 'weird', { view: '' }))).toEqual({ label: 'weird', tone: 'neutral' })
  })

  it('adds 物理模型未核 for papers with a model note (AUDIT_STANDARD 第 1 节)', () => {
    const c = lean.claims!['A1.claim_4']
    const withModel = { ...lean, models: { [c.paper]: '几何光学近似' } }
    expect(leanStatusTag(c, withModel)).toEqual({ label: 'Lean 确认有问题 · 物理模型未核', tone: 'vermilion' })
  })

  it('says the data is updating when the backend has not written a step yet', () => {
    expect(leanStatusTag(lean.claims!['A1.claim_1'])).toEqual({ label: '数据更新中', tone: 'neutral' })
    // view 是对象但没有 step（后端第一步写的旧形状）：同样不猜
    expect(leanStatusTag(claim('X.claim_1', 'X', 'refuted', { view: { confirmed: true, public: true } }))).toEqual({
      label: '数据更新中',
      tone: 'neutral',
    })
  })

  it('does not fall back to the plain status for a step this version does not know', () => {
    expect(leanStatusTag(at('some_new_step'))).toEqual({ label: '数据更新中', tone: 'neutral' })
  })

  it('counts done from the step only', () => {
    const data = sample()
    data.claims!['A1.claim_4'].view = { equiv: true, confirmed: true, public: false, step: 'reported' }
    expect(leanKpis(data).done).toBe(0)
    // 旧数据没有 view：不拿 checked / judge 猜
    delete data.claims!['A1.claim_4'].view
    expect(leanKpis(data).done).toBe(0)
  })
})

describe('groupClaimsByForm', () => {
  it('groups by form and sorts claims naturally by id', () => {
    const grouped = groupClaimsByForm(sample().claims)
    expect([...grouped.keys()].sort()).toEqual(['A1', 'A2'])
    expect(grouped.get('A1')!.map((c) => c.id)).toEqual([
      'A1.claim_1',
      'A1.claim_2',
      'A1.claim_3',
      'A1.claim_4',
      'A1.claim_10',
    ])
    expect(grouped.get('A2')!.map((c) => c.id)).toEqual(['A2.claim_1'])
  })

  it('returns an empty map without claims', () => {
    expect(groupClaimsByForm(undefined).size).toBe(0)
  })
})

describe('leanFormEntries', () => {
  const titles = { '1000.0001': 'Paper One', '1000.0002': 'Paper Two' }
  const entries = leanFormEntries(sample(), titles)

  it('sorts forms by issue descending', () => {
    expect(entries.map((e) => e.id)).toEqual(['A1', 'A2', 'A3', 'A4'])
  })

  it('resolves titles and groups claims into the entry', () => {
    expect(entries[0].title).toBe('Paper One')
    expect(entries[0].claims).toHaveLength(5)
    expect(entries[2].title).toBe('')
  })

  it('tags skipped and normal forms differently', () => {
    expect(entries[0].tag).toEqual({ label: '5 条 · @alice', tone: 'neutral' })
    expect(entries[2].allSkipped).toBe(true)
    expect(entries[2].tag).toEqual({ label: '暂时没法形式化 · @alice', tone: 'neutral' })
    expect(leanFormTag(true, 0, 'bob')).toEqual({ label: '暂时没法形式化 · @bob', tone: 'neutral' })
  })
})

describe('按首页读数筛选命题', () => {
  const data = sample()
  data.forms!.A2.user = 'desk-ai'
  const entries = leanFormEntries(data)
  it('参与者提交排除第二版和整篇跳过', () => {
    expect(filterLeanEntries(entries, 'forms').map(e => e.id)).toEqual(['A1'])
    expect(filterLeanEntries(entries, 'all')).toBe(entries)
  })
  it.each(['proved', 'frozen', 'done'] as const)('%s 的条数和顶部读数一致，不混入同份提交的其他命题', key => {
    const rows = filterLeanEntries(entries, key)
    expect(rows.flatMap(row => row.claims)).toHaveLength(leanKpis(data)[key])
    expect(rows[0].tag.label).toContain(rows[0].claims.length + ' 条')
    expect(rows[0].claims.every(c => c.status === (key === 'done' ? 'refuted' : key))).toBe(true)
    expect(entries[0].claims).toHaveLength(5)
  })
  it('筛选后可检索用户和命题编号', () => {
    const rows = filterLeanEntries(entries, 'frozen')
    expect(searchLeanEntries(rows, '@ALICE')).toHaveLength(1)
    expect(searchLeanEntries(rows, 'A1.claim_2')).toHaveLength(1)
    expect(searchLeanEntries(rows, 'A1.claim_3')).toHaveLength(0)
  })
})

describe('searchLeanEntries', () => {
  const titles = { '1000.0001': 'Ness-Helleseth function', '1000.0003': 'Skipped paper' }
  const entries = leanFormEntries(sample(), titles)

  it('matches form id, paper id, title and claim label', () => {
    expect(searchLeanEntries(entries, 'a2').map((e) => e.id)).toEqual(['A2'])
    expect(searchLeanEntries(entries, 'https://arxiv.org/abs/1000.0003v2').map(e => e.id)).toEqual(['A3'])
    expect(searchLeanEntries([{ ...entries[0], paper: 'math/0207208' }], 'math.NT/0207208').map(e => e.paper)).toEqual(['math/0207208'])
    expect(searchLeanEntries(entries, '1000.0003').map((e) => e.id)).toEqual(['A3'])
    expect(searchLeanEntries(entries, 'ness').map((e) => e.id)).toEqual(['A1'])
    expect(searchLeanEntries(entries, 'theorem 1').map((e) => e.id)).toEqual(['A1', 'A2'])
  })

  it('returns every entry for an empty query and none for a miss', () => {
    expect(searchLeanEntries(entries, '  ')).toBe(entries)
    expect(searchLeanEntries(entries, 'no-such-thing')).toEqual([])
  })
})

describe('lean issue notices', () => {
  it('offers prove/refute only for frozen claims, plus misformal unless retired', () => {
    const frozen = leanClaimNotices(claim('A1.claim_1', 'A1', 'frozen'))
    expect(frozen.map((n) => n.key)).toEqual(['prove', 'refute', 'misformal'])
    expect(frozen[0].title).toBe('prove A1.claim_1')
    expect(frozen[0].body).toContain('theorem solution : Audit.A1.claim_1 := by')
    expect(frozen[1].title).toBe('refute A1.claim_1')
    expect(frozen[1].body).toContain('theorem solution : ¬ Audit.A1.claim_1 := by')
    expect(frozen[2].body).toContain('形式化哪里和原文不一致')
    expect(leanClaimNotices(claim('A1.claim_2', 'A1', 'pending')).map((n) => n.key)).toEqual(['misformal'])
    expect(leanClaimNotices(claim('A1.claim_3', 'A1', 'retired'))).toEqual([])
  })

  it('gives form-level review/formalise entries, with a different body when all skipped', () => {
    const normal = leanFormNotices(form('A1', '1000.0001', 3), false)
    expect(normal.map((n) => n.title)).toEqual(['review A1', 'formalise 1000.0001'])
    expect(normal[0].body).toContain('按清单逐条审核')
    expect(normal[1].body).toContain('独立再形式化一遍')
    const skipped = leanFormNotices(form('A3', '1000.0003', 1), true)
    expect(skipped).toHaveLength(1)
    expect(skipped[0].title).toBe('formalise 1000.0003')
    expect(skipped[0].body).toContain('觉得上面的理由不成立')
  })

  it('builds the repository Lean file URL', () => {
    expect(leanFileUrl('A1')).toBe('https://github.com/lizaixi01/paper-audit-desk/blob/main/lean/Audit/A1.lean')
  })
})

describe('withLeanDetail', () => {
  const lean = {
    forms: { A1: { id: 'A1', paper: 'p' }, A2: { id: 'A2', paper: 'q', skipped: [{ label: 'own', why: 'kept' }] } },
    claims: {
      'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: 'p', status: 'frozen' },
      'A1.claim_2': { id: 'A1.claim_2', form: 'A1', paper: 'p', label: 'Own', plain: 'already' },
    },
  }
  it('returns the list as is until the detail arrives', () => {
    expect(withLeanDetail(lean, null)).toBe(lean)
    expect(withLeanDetail(null, { claims: {} })).toBeNull()
  })
  it('puts labels, plain text and skipped results back without touching what the data already has', () => {
    const out = withLeanDetail(lean, {
      claims: { 'A1.claim_1': { label: 'Thm 1', plain: '白话' }, 'A1.claim_2': { label: 'x', plain: 'other' } },
      forms: { A1: [{ label: 'Lemma 2', why: '不成立' }], A2: [{ label: 'x', why: 'y' }] },
    })!
    expect(out.claims!['A1.claim_1']).toEqual({ id: 'A1.claim_1', form: 'A1', paper: 'p', status: 'frozen', label: 'Thm 1', plain: '白话' })
    expect(out.claims!['A1.claim_2']).toBe(lean.claims['A1.claim_2'])
    expect(out.forms!.A1.skipped).toEqual([{ label: 'Lemma 2', why: '不成立' }])
    expect(out.forms!.A2).toBe(lean.forms.A2)
    expect(lean.claims['A1.claim_1']).not.toHaveProperty('label')
  })
})

describe('leanFromIndex', () => {
  const index = {
    forms: {
      A1: { paper: '2501.00001', user: 'u', version: 'v2', issue: 9, claims: [['claim_1', 'frozen'], ['claim_2', 'refuted', 'done'], ['claim_3', 'refuted', 'corrected', 'v4']] },
      A2: { paper: '2501.00002', user: 'w', all_skipped: true, claims: [] },
    },
  }
  const lean = leanFromIndex(index)!

  it('restores the lean.json shape with ids, papers and the backend view', () => {
    expect(lean.forms!.A1).toEqual({ id: 'A1', paper: '2501.00001', user: 'u', version: 'v2', issue: 9 })
    expect(lean.forms!.A2.all_skipped).toBe(true)
    expect(lean.claims!['A1.claim_1']).toEqual({ id: 'A1.claim_1', form: 'A1', paper: '2501.00001', user: 'u', status: 'frozen', view: '' })
    expect(lean.claims!['A1.claim_3'].corrected_in).toBe('v4')
  })

  it('uses the backend view for tags, done and the KPI instead of recomputing', () => {
    expect(isLeanDone(lean.claims!['A1.claim_2'])).toBe(true)
    expect(isLeanDone(lean.claims!['A1.claim_1'])).toBe(false)
    expect(leanStatusTag(lean.claims!['A1.claim_2']).label).toBe('Lean 确认有问题')
    expect(leanStatusTag(lean.claims!['A1.claim_3']).label).toBe('已在 v4 改正')
    expect(leanStatusTag(lean.claims!['A1.claim_1']).label).toBe('已冻结 · 可证明或证伪')
    expect(leanKpis(lean)).toEqual({ forms: 1, frozen: 1, proved: 0, done: 1 })
  })

  it('passes data that already has the lean.json shape through', () => {
    const full = { forms: {}, claims: {} }
    expect(leanFromIndex(full)).toBe(full)
    expect(leanFromIndex(null)).toBeNull()
  })
})
