import { describe, expect, it } from 'vitest'
import { arxivId, checkPaper, hasPersonal, recommendIssueUrl } from '../src/lib/recommend'

describe('arxivId', () => {
  it('accepts ids, links, versions and old-style ids', () => {
    for (const x of ['2501.01234', 'arXiv:2501.01234v2', 'https://arxiv.org/abs/2501.01234', 'arxiv.org/pdf/2501.01234v3.pdf']) {
      expect(arxivId(x)).toBe('2501.01234')
    }
    expect(arxivId('math/0207208v1')).toBe('math/0207208')
    expect(arxivId('hello')).toBeNull()
  })
})

describe('checkPaper', () => {
  const tasks = [{ id: '2501.00001' }]
  const papers = [{ id: '2501.00002' }]
  const proposals = [
    { id: '2501.00003', status: 'pending' },
    { id: '2501.00004', status: 'rejected', why: 'Mathlib 没有 LCD 码' },
  ]
  it('reports pool, audited, pending and earlier rejections', () => {
    expect(checkPaper('', tasks, papers, proposals).kind).toBe('empty')
    expect(checkPaper('x', tasks, papers, proposals).kind).toBe('bad')
    expect(checkPaper('2501.00001', tasks, papers, proposals).kind).toBe('task')
    expect(checkPaper('2501.00002v2', tasks, papers, proposals).kind).toBe('audited')
    expect(checkPaper('2501.00003', tasks, papers, proposals).kind).toBe('pending')
    expect(checkPaper('2501.00004', tasks, papers, proposals)).toEqual({ kind: 'rejected', why: 'Mathlib 没有 LCD 码' })
    expect(checkPaper('https://arxiv.org/abs/2501.00005', tasks, papers, proposals)).toEqual({ kind: 'ok', id: '2501.00005' })
  })
})

describe('recommend text', () => {
  it('flags names and affiliations', () => {
    expect(hasPersonal('高照省老师的论文')).toBe(true)
    expect(hasPersonal('Prof. Smith')).toBe(true)
    expect(hasPersonal('Theorem 3 的计数公式')).toBe(false)
  })
  it('prefills the add issue', () => {
    const u = recommendIssueUrl('2501.00005', ' Theorem 3 ')
    expect(u).toContain('title=' + encodeURIComponent('add 2501.00005'))
    expect(u).toContain('body=' + encodeURIComponent('Theorem 3'))
  })
})
