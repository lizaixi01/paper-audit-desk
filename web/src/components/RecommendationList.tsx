import { useState } from 'react'
import { Link } from 'react-router-dom'
import { fmtScore } from '../lib/activity'
import { relTime, term } from '../lib/format'
import { issueUrl, paperUrl } from '../lib/site'
import { proposalTitle } from '../lib/recommend'
import { recommendationStage, type AuditCount, type Recommendation } from '../lib/workspace'
import type { Claim } from '../lib/types'
import MathText from './MathText'
import SearchInput from './SearchInput'

const STEP = 10
const PHASES = ['查论文资料', '找全文', '入池', '领取', '审完']
const GROUPS = ['全部', '审核中', '已入池', '未入池']
const group = ({ status }: Recommendation) => status === 'accepted' ? 2 :
  ['waiting_metadata', 'waiting_pdf', 'pending'].includes(status || '') ? 1 : 3

export function Meter({ label, done, total }: { label: string; done: number; total: number }) {
  if (!total) return null
  return (
    <div className="mp-meter">
      <div><span>{label}</span><span className="num">{done} / {total} 条</span></div>
      <progress aria-label={label} value={done} max={total} />
    </div>
  )
}

export default function RecommendationList({ items, claims, counts }: {
  items: Recommendation[]; claims?: Record<string, Claim> | null; counts: Map<string, AuditCount>
}) {
  const [q, setQ] = useState('')
  const [filter, setFilter] = useState(0)
  const [shown, setShown] = useState(STEP)
  const matches = items.filter(p => term(p.id + ' ' + (p.title || '')).includes(term(q)))
  const results = matches.filter(p => !filter || group(p) === filter)
  return (
    <section data-recommendations={items.length} aria-label="推荐记录">
      <div className="mp-list-heading">
        <h3>推荐记录 <span className="text-dim">· 推荐分 {fmtScore(items.reduce((n, p) => n + p.points, 0))}</span></h3>
        <Link className="link-quiet text-sm" to="/join?section=recommend">推荐一篇论文 →</Link>
      </div>
      {items.length > 0 && <>
        <div className="mp-rec-controls">
          <div className="mp-filter" role="group" aria-label="按推荐状态筛选">
            {GROUPS.map((label, i) => <button type="button" key={label} aria-pressed={i === filter}
              onClick={() => { setFilter(i); setShown(STEP) }}>
              {label} <span className="num">{i ? matches.filter(p => group(p) === i).length : matches.length}</span>
            </button>)}
          </div>
          <SearchInput label="搜索推荐论文" placeholder="论文编号或标题" value={q}
            onChange={value => { setQ(value); setShown(STEP) }} />
        </div>
        <p className="mp-note">每篇显示最近一次推荐。等待全文或审核时，系统会继续处理。</p>
      </>}
      {!results.length && <p className="py-4 text-dim">{items.length ? '这里没有匹配的推荐。' : '还没有推荐记录。'}</p>}
      {results.slice(0, shown).map(p => {
        const audit = counts.get(p.id)
        const { step, label } = recommendationStage(p, claims?.[p.id], audit)
        return (
          <article key={p.id} className="mp-paper" data-recommended={p.id}>
            <div className="mp-paper-head">
              <a className="mp-paper-title" href={paperUrl(p.id)} target="_blank" rel="noreferrer">
                <span className="num text-xs text-dim">{p.id}</span>
                <span className="mp-paper-name"><MathText text={proposalTitle(p) || '查看原文'} /></span>
              </a>
              <span className="mp-chip" data-tone={step < 0 ? 'neutral' : step < 3 ? 'wait' : 'good'}>{label}</span>
            </div>
            {step >= 0 && <ol className="mp-rail" aria-label="推荐进度">
              {PHASES.map((name, i) => <li key={name} data-passed={i < step}
                aria-current={i === step ? 'step' : undefined}>{name}</li>)}
            </ol>}
            {step >= 3 && audit && <Meter label="全篇已审完的主结论" done={audit.finished} total={audit.total} />}
            {step < 0 && p.why && <p className="mp-why">{p.why}</p>}
            <div className="mt-3 flex flex-wrap items-center gap-x-5 gap-y-2 text-sm text-dim">
              {p.at && <span>{relTime(p.at)}推荐</span>}
              {p.issue && <a className="link-quiet" href={issueUrl(p.issue)} target="_blank" rel="noreferrer">查看回执 #{p.issue}</a>}
              {step >= 4 && <Link className="link-quiet" to={'/results?paper=' + encodeURIComponent(p.id)}>查看审计进度</Link>}
              {p.points > 0 && <b className="text-mineral">+{fmtScore(p.points)} 分</b>}
            </div>
          </article>
        )
      })}
      {results.length > shown && <button type="button" className="link-quiet mt-4" onClick={() => setShown(shown + STEP)}>
        再显示 {Math.min(STEP, results.length - shown)} 篇
      </button>}
    </section>
  )
}
