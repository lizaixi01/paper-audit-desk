import { describe, expect, it } from 'vitest'
import { arxivId, checkPaper, paperRef, proposalTitle, recommendIssueUrl, STATUS_LABEL } from '../src/lib/recommend'

describe('arxivId', () => {
  it('accepts ids, links, versions and old-style ids', () => {
    for (const x of ['2501.01234', 'arXiv:2501.01234v2', 'https://arxiv.org/abs/2501.01234',
      'arxiv.org/pdf/2501.01234v3.pdf', 'https://arxiv.org/pdf/2501.01234.PDF?download=1']) {
      expect(arxivId(x)).toBe('2501.01234')
    }
    expect(arxivId('math/0207208v1')).toBe('math/0207208')
    expect(arxivId('arXiv:math/0207208v2#page=1')).toBe('math/0207208')
    expect(arxivId('https://ARXIV.ORG/pdf/math.NT/0207208V3.pdf')).toBe('math/0207208')
    expect(arxivId('HEP-TH/9212084v1')).toBe('hep-th/9212084')
    expect(arxivId('hello')).toBeNull()
  })
})

describe('checkPaper', () => {
  const id = 'doi:10.5277/oa160312'
  it.each([
    ['waiting_metadata', '等论文信息'],
    ['waiting_pdf', '等公开全文'],
  ])('blocks duplicate DOI recommendations during %s', (status, label) => {
    const registered = { id, status }
    const previous = { id, status: 'rejected', why: '旧记录' }
    expect(checkPaper('https://doi.org/10.5277/OA160312', [], [], [previous, registered])).toEqual({ kind: status })
    expect(STATUS_LABEL[status].label).toBe(label)
    expect(checkPaper(id, [], [], [registered, { id, status: 'pending' }]).kind).toBe('pending')
    expect(checkPaper(id, [{ id }], [], [registered]).kind).toBe('task')
    expect(checkPaper(id, [], [{ id }], [registered]).kind).toBe('audited')
  })
  it('shows a placeholder until the DOI has a title', () => {
    const p = { id, status: 'waiting_metadata' }
    expect(proposalTitle(p)).toBe('正在获取论文标题')
    expect(proposalTitle({ ...p, title: ' ' })).toBe('正在获取论文标题')
    expect(proposalTitle({ ...p, title: 'A paper' })).toBe('A paper')
  })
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
  it('prefills the add issue', () => {
    const u = recommendIssueUrl('2501.00005', ' Theorem 3 ')
    expect(u).toContain('title=' + encodeURIComponent('add 2501.00005'))
    expect(u).toContain('body=' + encodeURIComponent('Theorem 3'))
  })
})

describe('paperRef', () => {
  it('reads DOIs the same way as tools/desk.py paper_ref', () => {
    expect(paperRef('10.3390/Photonics13010070')).toBe('doi:10.3390/photonics13010070')
    expect(paperRef('https://doi.org/10.1364/oe.388832.')).toBe('doi:10.1364/oe.388832')
    expect(paperRef('doi:10.48550/arXiv.2501.01234')).toBe('2501.01234')
    expect(paperRef('arXiv:2501.01234v2')).toBe('2501.01234')
    expect(paperRef('hello')).toBeNull()
  })

  it('checks DOI papers against the pool', () => {
    const tasks = [{ id: 'doi:10.3390/photonics13010070' }]
    expect(checkPaper('https://doi.org/10.3390/PHOTONICS13010070', tasks, [], []).kind).toBe('task')
    expect(checkPaper('10.5277/oa160312', tasks, [], [])).toEqual({ kind: 'ok', id: 'doi:10.5277/oa160312' })
  })
})
