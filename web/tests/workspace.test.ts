import { describe, expect, it } from 'vitest'
import { peopleOf } from '../src/lib/activity'
import { checkPaper, recommendPrompt } from '../src/lib/recommend'
import { activeDuties, auditCounts, progressPrompt, recommendationsFor, recommendationStage } from '../src/lib/workspace'
import type { ProgressData } from '../src/lib/types'

describe('个人进度', () => {
  it('到期的复核从待办消失，未过期或无期限的继续显示', () => {
    const base = { id: 'a', k: 'duty', paper: 'p', title: 't', next: '', say: '', until: '2026-12-20T09:53:11Z' }
    const rows = [base, { ...base, id: 'b', until: '2026-12-20T10:00:00Z' }, { ...base, id: 'c', k: 'peer_equiv', until: undefined }]
    expect(activeDuties(rows, Date.parse(base.until)).map(d => d.id)).toEqual(['b', 'c'])
  })

  it('没有积分或领题也能按推荐、复核和旧推荐分找到人，忽略大小写', () => {
    const progress: ProgressData = { schema: 1, stages: [], kinds: {}, users: {
      reviewer: { user: 'Reviewer', points: 0, todo: 0, wait: 0, done: 0, act_papers: 0, claimed: 0, papers: [] },
    } }
    const people = peopleOf(null, null, null, [{ id: 'a', user: 'Ali' }, { id: 'b', user: 'ali' }], progress,
      [{ user: 'Old', kind: 'recommend' }])
    expect(people.map(p => p.user)).toEqual(['Ali', 'Old', 'Reviewer'])
    expect(people.every(p => p.total === 0)).toBe(true)
  })

  it('每篇显示本人的最新推荐，包含旧推荐分，其他人的记录单独隔开', () => {
    const rows = recommendationsFor('ME', [
      { id: 'a', user: 'me', status: 'rejected' }, { id: 'b', user: 'me', status: 'waiting_pdf' },
      { id: 'a', user: 'Me', status: 'accepted' }, { id: 'a', user: 'other', status: 'pending' },
    ], [
      { user: 'me', kind: 'recommend', paper: 'a', points: 7 }, { user: 'me', kind: 'audit', paper: 'a', points: 21 },
      { user: 'Me', kind: 'recommend', paper: 'old', points: 14 }, { user: 'other', kind: 'recommend', paper: 'b', points: 15 },
    ])
    expect(rows.map(p => [p.id, p.status, p.points])).toEqual([['a', 'accepted', 7], ['b', 'waiting_pdf', 0], ['old', 'accepted', 14]])
    expect(recommendationStage(rows[0]).step).toBe(3)
    expect(recommendationStage(rows[1]).step).toBe(1)
  })

  it('收到多笔审计分也只取一次全篇进度，不能用推荐得分或发过提交代替审完', () => {
    const credit = { user: 'Bob', paper: 'a', kind: 'audit', total: 117, finished: 50, complete: false }
    const counts = auditCounts([credit, credit, { ...credit, kind: 'recommend', complete: true }, { ...credit, paper: 'b', finished: 120 }])
    expect([...counts.values()]).toEqual([{ total: 117, finished: 50, complete: false }])
    const p = { id: 'a', status: 'accepted' }
    expect(recommendationStage(p, { status: 'done' }, counts.get('a')).label).toBe('审计中')
    expect(recommendationStage(p, { status: 'claimed' }).label).toBe('已领取')
    expect(recommendationStage(p, undefined, { total: 117, finished: 117, complete: true }).label).toBe('已审完')
    expect(recommendationStage({ ...p, status: 'rejected' }).step).toBe(-1)
    expect(recommendationStage({ ...p, status: 'error' }).step).toBe(-1)
  })

  it('提示词限定已选论文，已有记录只读，待办不领新论文', () => {
    const id = '2501.01234'
    const note = '定理 2\n含 "引号"'
    const prompt = recommendPrompt(id, note)
    expect(prompt).toContain('recommend_paper')
    expect(prompt).toContain('preview=true')
    expect(JSON.parse(prompt.split('\n').at(-1)!)).toEqual({ paper: id, note })
    expect(checkPaper(id, [], [], [{ id, status: 'accepted' }]).kind).toBe('task')
    const requested = 'doi:10.5277/oa160312'
    expect(checkPaper(requested, [], [], [{ id, requested_doi: requested, status: 'pending' }]).kind).toBe('pending')
    const lookup = recommendPrompt(id, '', true)
    expect(lookup).not.toContain('preview=false')
    expect(lookup).not.toContain('desk.py add')
    expect(progressPrompt('bob', true)).toContain('不要领新论文')
    expect(progressPrompt('bob', false)).toContain('只查询，不提交')
  })
})
