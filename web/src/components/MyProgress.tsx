import { useEffect, useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { useData } from '../lib/useData'
import ErrorBar from './ErrorBar'
import { fmtInt } from '../lib/format'
import { paperUrl } from '../lib/site'
import MathText from './MathText'
import CopyButton from './CopyButton'
import RecommendationList, { Meter } from './RecommendationList'
import { activeDuties, auditCounts, recommendationsFor, progressPrompt, type AuditCount } from '../lib/workspace'
import type { Claim, LeanCredit, Proposal } from '../lib/types'
import type { ProgressData, ProgressDuty, ProgressHistoryRow, ProgressPaper, ProgressRow, ProgressTone, ProgressUser } from '../lib/types'
import '../styles/progress.css'

const TONES: { tone: ProgressTone; label: string }[] = [
  { tone: 'good', label: '证明成立' },
  { tone: 'problem', label: '确认实质性问题' },
  { tone: 'minor', label: '只是笔误或轻微' },
  { tone: 'neutral', label: '已结束，无结论' },
  { tone: 'wait', label: '在等结果' },
  { tone: 'todo', label: '要你处理' },
]
const DONE: ProgressTone[] = ['good', 'problem', 'minor', 'neutral']
type Filter = 'all' | 'todo' | 'wait' | 'done'
type View = Filter | 'recommended'
const STEP = 10

function toneCounts(data: ProgressData, rows: ProgressRow[]) {
  const out: Record<ProgressTone, number> = { good: 0, problem: 0, minor: 0, neutral: 0, wait: 0, todo: 0 }
  for (const r of rows) {
    const k = data.kinds[r.k]
    if (k) out[k.tone]++
  }
  return out
}

function paperState(p: ProgressPaper): Exclude<Filter, 'all'> | 'history' {
  if (p.act) return 'todo'
  if (p.wait) return 'wait'
  return p.done ? 'done' : 'history'
}

type Props = {
  data?: ProgressData | null; compact: boolean; user: string; isMe: boolean; showRecommended?: boolean
  proposals?: Proposal[] | null; credits?: LeanCredit[] | null; claims?: Record<string, Claim> | null
}

export function ProgressQuery({ user = '' }: { user?: string }) {
  return (
    <section className="mp-agent" aria-label="用 AI 查自己的进度">
      <h3>用 AI 查自己的进度</h3>
      <CopyButton text={progressPrompt(user, false)} label="复制查进度提示词" />
    </section>
  )
}

export default function MyProgress({ data: summary, compact, user, isMe, proposals, credits, claims, showRecommended }: Props) {
  const [expanded, setExpanded] = useState(false)
  const files = compact && expanded ? ['progress'] as const : [] as const
  const details = useData(files, files)
  const data = details.data.progress ?? summary
  const more = compact && !details.data.progress
  const pendingDetail = details.error ? <ErrorBar message="没取到结论详情" onRetry={details.retry} /> :
    <p className="py-3 text-dim" role="status">正在加载结论详情…</p>
  const who = isMe ? '你' : ' @' + user + ' '
  const me: ProgressUser | undefined = data?.users?.[user.toLowerCase()]
  const counts = useMemo(() => auditCounts(credits), [credits])
  const recommended = useMemo(() => recommendationsFor(user, proposals, credits), [user, proposals, credits])
  const [selection, setSelection] = useState<View | null>(null)
  const filter = selection ?? (showRecommended || (!me && recommended.length) ? 'recommended' : 'all')
  const [shown, setShown] = useState(STEP)

  const all = useMemo(() => (data && me ? me.papers.flatMap((p) => p.rows) : []), [data, me])
  const tones = useMemo(() => (data ? toneCounts(data, all) : null), [data, all])
  // 第 1 站按篇算（领了还没交的论文），其余各站按结论条数算。
  const stageCounts = useMemo(() => {
    if (!data || !me) return []
    return data.stages.map((_, i) => i === 0 ? me.claimed : me.papers.reduce((n, p) => n + (p.stages[i] || 0), 0))
  }, [data, me])
  const byFilter = useMemo(() => {
    const out: Record<Filter, ProgressPaper[]> = { all: [], todo: [], wait: [], done: [] }
    for (const p of me?.papers || []) {
      out.all.push(p)
      const state = paperState(p)
      if (state !== 'history') out[state].push(p)
    }
    return out
  }, [me])

  const [now, setNow] = useState(Date.now)
  const duties = useMemo(() => activeDuties(me?.duties || [], now), [me, now])
  useEffect(() => {
    const next = Math.min(...duties.map(d => d.k === 'duty' && d.until ? Date.parse(d.until) : Infinity).filter(Number.isFinite))
    if (!Number.isFinite(next)) return
    const tick = () => setNow(Date.now())
    const timer = window.setTimeout(tick, Math.min(2_147_483_647, Math.max(0, next - Date.now())))
    document.addEventListener('visibilitychange', tick)
    return () => {
      window.clearTimeout(timer)
      document.removeEventListener('visibilitychange', tick)
    }
  }, [duties])
  const pending = duties.length + byFilter.todo.length
  const list = filter === 'recommended' ? [] : byFilter[filter]
  const showDuties = (filter === 'all' || filter === 'todo') && !!duties.length
  const select = (view: View) => {
    setSelection(filter === view ? 'all' : view)
    setShown(STEP)
  }
  const done = me?.done || 0
  const total = all.length
  const admitted = recommended.filter(r => r.status === 'accepted').length

  return (
    <div className="my-progress" data-my-progress={user}>
      <div className="mp-tiles" role="group" aria-label="选择要看的进度">
        <Tile tone="todo" value={data ? pending : undefined} label="待处理" note={duties.length + ' 条复核 · ' + byFilter.todo.length + ' 篇论文'}
          active={filter === 'todo'} onClick={() => select('todo')} />
        <Tile tone="wait" value={data ? byFilter.wait.length : undefined} label="等结果" note="暂时不用动手"
          active={filter === 'wait'} onClick={() => select('wait')} />
        <Tile tone="good" value={data ? byFilter.done.length : undefined} label="已结束" note="个人提交都已结束"
          active={filter === 'done'} onClick={() => select('done')} />
        <Tile tone="good" value={proposals && credits ? recommended.length : undefined} label="推荐论文" note={admitted + ' 篇已入池'}
          active={filter === 'recommended'} onClick={() => select('recommended')} />
      </div>
      <div className="mp-actions">
        <button className="link-quiet text-sm" type="button" aria-pressed={filter === 'all'} onClick={() => select('all')}>
          全部论文和复核
        </button>
        {isMe && pending > 0 && <CopyButton text={progressPrompt(user, true)} label="复制待办提示词" />}
      </div>

      {filter === 'recommended' ? <RecommendationList items={recommended} claims={claims} counts={counts} />
        : !data || !data.kinds || !data.stages ? <p className="py-4 text-base text-dim">进度数据还在生成，稍后刷新再看。</p>
        : !me || !tones ? <p className="py-4 text-base text-dim">{who}还没有交过论文。</p>
        : <>
          {showDuties && <Duties duties={duties} who={who} />}
          {total > 0 && filter === 'all' && <div className="mp-summary">
            <Meter label="个人提交进度 · 已结束" done={done} total={total} />
            <details className="mp-detail">
              <summary>看结论分布和各步进度</summary>
              <ToneBar counts={tones} total={total} big />
              <ul className="mp-legend" aria-label="颜色说明">
                {TONES.map(({ tone, label }) => (
                  <li key={tone}><span className="mp-dot" data-tone={tone} aria-hidden="true" />{label} <b className="num">{fmtInt(tones[tone])}</b></li>
                ))}
              </ul>
              <ol className="mp-pipeline" aria-label="每步停着多少">
                {data.stages.map((stage, i) => (
                  <li key={stage} data-active={stageCounts[i] > 0 || undefined} data-last={i === data.stages.length - 1 || undefined}>
                    <span className="mp-node num">{fmtInt(stageCounts[i])}</span>
                    <span className="mp-stage">{stage}{i === 0 ? '（篇）' : '（条）'}</span>
                  </li>
                ))}
              </ol>
              <p className="mp-note">已结束包含没有结论的提交。整篇是否审完，按全部主结论单独统计。</p>
            </details>
          </div>}
          {list.length ? (
            <div className="mp-papers">
              {list.slice(0, shown).map(p => <PaperCard key={p.paper} data={data} paper={p} who={who}
                audit={counts.get(p.paper)} pending={more ? pendingDetail : null} load={() => setExpanded(true)} />)}
            </div>
          ) : !showDuties && (
            <p className="py-4 text-base text-dim">{filter === 'todo' ? '现在没有待办。' : '这一类没有论文。'}</p>
          )}
          {list.length > shown && (
            <button type="button" className="link-quiet mt-4 text-base" onClick={() => setShown(shown + STEP)}>
              再显示 {Math.min(STEP, list.length - shown)} 篇（还有 {list.length - shown} 篇）
            </button>
          )}
        </>}
    </div>
  )
}

function Duties({ duties, who }: { duties: ProgressDuty[]; who: string }) {
  const [shown, setShown] = useState(STEP)
  return (
    <section className="mp-duties" data-mp-duties={duties.length} aria-label="复核待办">
      <h3 className="mp-h3">派给{who}的复核 <span className="num text-dim">{duties.length}</span></h3>
      <p className="mp-note">
        每条先照原文独立写出第二版 Lean，提交后再证明两版等价。
      </p>
      <ul className="mp-duty-list">
        {duties.slice(0, shown).map((d) => (
          <li key={d.id} data-duty={d.k}>
            <span className="mp-dot" data-tone="todo" aria-hidden="true" />
            <a href={paperUrl(d.paper)} target="_blank" rel="noreferrer" className="link-quiet">
              <span className="num text-xs text-dim">{d.of || d.id}</span>
              {d.label ? <span> {d.label}</span> : null}
              {d.title ? <span className="text-dim"> · <MathText text={d.title} /></span> : null}
            </a>
            <span className="mp-why">{d.k === 'duty' ? '第 1 步，照原文盲写第二版' : '第 2 步，证明两版等价'}{d.until ? <>，<span className="num">{d.until.slice(5, 16).replace('T', ' ')}</span> 前交（UTC）</> : null}</span>
            <details className="mp-detail">
              <summary>查看 AI 命令</summary>
              <code className="mp-duty-cmd">{d.next}</code>
            </details>
          </li>
        ))}
      </ul>
      {duties.length > shown && <button type="button" className="link-quiet mt-4" onClick={() => setShown(shown + STEP)}>
        再显示 {Math.min(STEP, duties.length - shown)} 条复核
      </button>}
    </section>
  )
}

function Tile({ tone, value, label, note, active, onClick }: {
  tone: ProgressTone; value?: number; label: string; note: string; active: boolean; onClick: () => void
}) {
  return (
    <button type="button" className="mp-tile" data-tone={tone} aria-pressed={active} onClick={onClick}>
      <span className="mp-tile-label"><span className="mp-dot" data-tone={tone} aria-hidden="true" />{label}</span>
      <span><span className="mp-tile-value num">{value === undefined ? '—' : fmtInt(value)}</span> <span className="text-sm text-dim">{tone === 'todo' ? '项' : '篇'}</span></span>
      <span className="mp-tile-note">{value === undefined ? '等数据更新' : note}</span>
    </button>
  )
}

function ToneBar({ counts, total, big }: { counts: Record<ProgressTone, number>; total: number; big?: boolean }) {
  const text = TONES.filter(({ tone }) => counts[tone]).map(({ tone, label }) => label + ' ' + counts[tone]).join('，')
  return (
    <div className={'mp-bar' + (big ? ' mp-bar-big' : '')} role="img" aria-label={'共 ' + total + ' 条：' + (text || '无')}>
      {TONES.map(({ tone }) => counts[tone] ? (
        <span key={tone} data-tone={tone} style={{ flexGrow: counts[tone] }} />
      ) : null)}
    </div>
  )
}

function PaperCard({ data, paper, who, audit, pending, load }: {
  data: ProgressData; paper: ProgressPaper; who: string; audit?: AuditCount; pending: React.ReactNode; load: () => void
}) {
  const [expanded, setExpanded] = useState(false)
  const counts = toneCounts(data, paper.rows)
  const total = paper.rows.length
  const done = total - paper.todo - paper.wait
  // 这篇论文最慢的一条停在哪一站（还没完成的里面最靠前的）。
  const open = paper.rows.filter((r) => !DONE.includes(data.kinds[r.k]?.tone))
  const slowest = open.length ? Math.min(...open.map((r) => data.kinds[r.k]?.stage ?? 0)) : data.stages.length - 1
  const state = paperState(paper)
  const groups = useMemo(() => {
    const m = new Map<string, ProgressRow[]>()
    for (const r of paper.rows) {
      if (!m.has(r.k)) m.set(r.k, [])
      m.get(r.k)!.push(r)
    }
    return [...m.entries()]
  }, [paper.rows])

  return (
    <article className="mp-paper" data-progress-paper={paper.paper} data-state={state}>
      <div className="mp-paper-head">
        <Link to={'/results?paper=' + encodeURIComponent(paper.paper)} state={{ fromList: '我的进度' }}
          className="mp-paper-title" title={paper.title || paper.paper}>
          <span className="num text-xs text-dim">{paper.paper}</span>
          <span className="mp-paper-name"><MathText text={paper.title || '（标题待补）'} /></span>
        </Link>
        <span className="mp-chip" data-tone={state === 'done' ? 'good' : state === 'history' ? 'neutral' : state}>
          {state === 'todo' ? (paper.claimed != null ? '待提交' : '待处理') : state === 'wait' ? '等结果' : state === 'done' ? (audit?.complete ? '已审完' : '提交已结束') : '历史版本'}
        </span>
      </div>

      {audit ? <Meter label="全篇已审完的主结论" done={audit.finished} total={audit.total} />
        : total > 0 && <Meter label="已结束的提交" done={done} total={total} />}
      {(total > 0 || paper.claimed != null) && <p className="mp-paper-line">
        {total > 0 ? <>
          {audit ? <>已交 {total} 条，结束 {done} 条</> : <>已交 {total} 条</>}
          {paper.wait ? <>，<span className="num">{paper.wait}</span> 条在等结果</> : null}
          {paper.todo ? <>，<b className="mp-todo-text"><span className="num">{paper.todo}</span> 条要{who}处理</b></> : null}
          {open.length ? <span className="text-dim"> · 最慢的一条在第 {slowest + 1} 站「{data.stages[slowest]}」</span> : null}
        </> : <>论文领到了，等{who}的 AI 把它写成 Lean 交上来（第 1 站）</>}
      </p>}

      {paper.missing?.length ? (
        <p className="mp-missing">
          <span className="mp-dot" data-tone="todo" aria-hidden="true" />
          还有 {paper.missing.length} 条主要结论没写成 Lean：{paper.missing.slice(0, 6).join('、')}{paper.missing.length > 6 ? ' 等' : ''}。补上才能拿全篇的分。
        </p>
      ) : null}

      {total > 0 && (
        <details className="mp-detail" onToggle={e => { setExpanded(e.currentTarget.open); if (e.currentTarget.open) load() }}>
          <summary>看每条结论</summary>
          <ToneBar counts={counts} total={total} />
          {expanded && pending}
          {expanded && !pending && groups.map(([k, rows]) => {
            const kind = data.kinds[k]
            return (
              <div key={k} className="mp-group">
                <p className="mp-group-head">
                  <span className="mp-dot" data-tone={kind?.tone} aria-hidden="true" />
                  <b>{kind?.say || k}</b>
                  <span className="text-dim"> · <span className="num">{rows.length}</span> 条 · 第 {(kind?.stage ?? 0) + 1} 站</span>
                </p>
                <ul>
                  {rows.map((r) => (
                    <li key={r.id}>
                      <span className="num text-xs text-dim">{r.id}</span>
                      {r.label ? <span> {r.label}</span> : null}
                      {r.why ? <span className="mp-why">AI 的意见：{r.why}</span> : null}
                    </li>
                  ))}
                </ul>
              </div>
            )
          })}
        </details>
      )}
      {(paper.historyCount || paper.history?.length) ? <PaperHistory load={load} count={paper.historyCount} rows={paper.history || []} pending={pending} /> : null}
    </article>
  )
}

function PaperHistory({ rows, count, pending, load }: {
  rows: ProgressHistoryRow[]; count?: number; pending: React.ReactNode; load: () => void
}) {
  const [open, setOpen] = useState(false)
  const groups = [
    { label: '新版未找到对应标签', matched: false },
    { label: '新版有对应标签或跳过说明', matched: true },
  ]
  return (
    <details className="mp-detail" onToggle={e => { setOpen(e.currentTarget.open); if (e.currentTarget.open) load() }}>
      <summary>看历史版本（{fmtInt(count ?? rows.length)} 条）</summary>
      {open && pending}
      {open && !pending && groups.map(({ label, matched }) => {
        const items = rows.filter((r) => r.matched === matched)
        return items.length > 0 && (
          <div className="mp-group" key={label}>
            <p className="mp-group-head">{label} · {fmtInt(items.length)} 条</p>
            <ul>
              {items.map((r) => (
                <li key={r.id}>
                  <span className="num text-xs text-dim">{r.id}</span> {r.label}
                  <span className="text-dim"> · 新版 {r.replacement}</span>
                  {r.why && <span className="mp-why">{r.why}</span>}
                </li>
              ))}
            </ul>
          </div>
        )
      })}
    </details>
  )
}
