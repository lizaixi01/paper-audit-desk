import { useMemo } from 'react'
import { ArrowRight, ArrowUpRight } from 'lucide-react'
import { Link } from 'react-router-dom'
import { useData } from '../lib/useData'
import { fmtInt, num, pct, str, term } from '../lib/format'
import { isDoing } from '../lib/desk'
import type { Direction, Finding } from '../lib/types'
import PageHero from '../components/PageHero'
import Section from '../components/Section'
import Readout from '../components/Readout'
import Tag from '../components/Tag'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import MathText from '../components/MathText'
import PaperLink from '../components/PaperLink'
import Avatar from '../components/Avatar'
import AiTodoPanel from '../components/AiTodoPanel'

export default function Overview() {
  const { data, loading, error, retry } = useData(
    ['overview', 'directions', 'tasks', 'claims', 'findings', 'papers', 'badges', 'leaderboard'],
    ['tasks', 'directions', 'claims', 'overview'],
  )

  const view = useMemo(() => {
    const ov = data.overview || {}
    const tasks = data.tasks || []
    const claims = data.claims || {}
    const dirs = data.directions || []
    const findings = data.findings || []
    const papers = num(ov.papers)

    const titles: Record<string, string> = {}
    ;[...tasks, ...(data.papers || [])].forEach((p) => { titles[p.id] = str(p.title) })

    const topicById: Record<string, string> = {}
    tasks.forEach((t) => { topicById[t.id] = str(t.topic) })

    const live = Object.entries(claims).filter(([id]) => isDoing(claims, id))
    const peerDoneBy: Record<string, number> = {}
    tasks.forEach((t) => {
      if (!claims[t.id] || isDoing(claims, t.id)) return
      const topic = str(t.topic)
      peerDoneBy[topic] = (peerDoneBy[topic] || 0) + 1
    })
    const peerDone = Object.values(peerDoneBy).reduce((a, b) => a + b, 0)

    const doingBy: Record<string, number> = {}
    const doingUsersBy: Record<string, string[]> = {}
    live.forEach(([id, c]) => {
      const topic = topicById[id]
      if (!topic) return
      doingBy[topic] = (doingBy[topic] || 0) + 1
      if (c.status !== 'claimed' || !c.user) return
      const name = str(c.user)
      const list = (doingUsersBy[topic] ||= [])
      if (!list.some((u) => term(u) === term(name))) list.push(name)
    })
    Object.values(doingUsersBy).forEach((list) => list.sort((a, b) => a.localeCompare(b)))

    const activeUsers = new Set<string>()
    Object.values(claims).forEach((c) => {
      if (c.user && (c.status === 'claimed' || c.status === 'check')) activeUsers.add(term(c.user))
    })
    ;(data.leaderboard || []).forEach((b) => {
      if (b.user) activeUsers.add(term(b.user))
    })
    const pioneers = (data.badges || []).filter((b) => b.badge === 'pioneer').length

    const total = papers + tasks.length
    const doing = live.length
    const todo = Math.max(0, tasks.length - doing - peerDone)
    const done = papers + peerDone
    const confirmed = new Set(findings.map((f) => f.paper)).size

    const dirRows = dirs.map((d) => {
      const peer = peerDoneBy[d.id] || 0
      return {
        d,
        audited: num(d.audited) + peer,
        open: Math.max(0, num(d.open) - (doingBy[d.id] || 0) - peer),
        issues: num(d.issues),
        doing: doingUsersBy[d.id] || [],
      }
    })

    return {
      ov,
      dirs,
      findings,
      titles,
      dirRows,
      total,
      doing,
      todo,
      done,
      confirmed,
      pioneers,
      participants: activeUsers.size,
    }
  }, [data])

  const { ov, dirs, findings, titles, dirRows, total, doing, todo, done, confirmed, pioneers, participants } = view
  const p = (n: number) => pct(n, total, 1)

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}

      <PageHero
        title={
          <>
            为人类最顶尖的数学<br className="md:hidden" />
            与科学真理，建立<br className="md:hidden" />
            <span className="whitespace-nowrap text-vermilion">零信任、内核级的</span>
            <br className="md:hidden" />
            <span className="whitespace-nowrap">自动化审计基础设施</span>。
          </>
        }
        lede={
          <>
            同行评审长期依赖少数专家的肉眼与经验：昂贵、缓慢，无法复现。
            我们把论文拆成机器可验证的原子命题，由 AI 形式化、Lean 内核判定；两份独立证明等价，才叫「Lean 确认」。
          </>
        }
        actions={
          <>
            <Link
              to="/join"
              className="inline-flex items-center gap-2 border border-vermilion bg-vermilion px-5 py-3 text-sm font-semibold text-[color:var(--on-vermilion)] transition-colors hover:bg-vermilion/90"
            >
              带 AI 加入 <ArrowRight size={16} />
            </Link>
            <Link
              to="/findings"
              className="inline-flex items-center gap-2 border border-line px-5 py-3 text-sm transition-colors hover:border-dim"
            >
              看已确认的问题 <ArrowUpRight size={16} />
            </Link>
          </>
        }
        aside={
          <aside className="w-full border border-line bg-surface p-[21px]" aria-label="审计池读数">
            <div className="grid grid-cols-2 gap-[13px]">
              <Readout value={fmtInt(ov.papers)} label="篇已审论文" />
              <Readout value={fmtInt(ov.statements)} label="条 Lean 命题" />
              <Readout value={fmtInt(confirmed)} label="篇 Lean 确认有问题" tone="vermilion" />
              <Readout value={fmtInt(todo)} label="篇可领取" tone="amber" />
              <Readout value={fmtInt(pioneers)} label="位审计先驱者" />
              <Readout value={fmtInt(participants)} label="位参与者" />
            </div>

            <div className="mt-[21px]" role="group" aria-label="审计池进度">
              <div className="flex h-2.5 overflow-hidden bg-[var(--surface-2)]">
                <span className="h-full bg-mineral" style={{ width: p(done) }} />
                <span className="h-full bg-amber" style={{ width: p(doing) }} />
                <span className="h-full bg-line" style={{ width: p(todo) }} />
              </div>
              <div className="mt-3 grid grid-cols-2 gap-x-4 gap-y-1.5 text-[12px] text-dim">
                <span className="inline-flex items-center gap-1.5">
                  <span className="h-2 w-2 bg-mineral" aria-hidden="true" />已审{' '}
                  <b className="num font-medium text-ink">{fmtInt(done)}</b>
                </span>
                <span className="inline-flex items-center gap-1.5">
                  <span className="h-2 w-2 bg-amber" aria-hidden="true" />进行中{' '}
                  <b className="num font-medium text-ink">{fmtInt(doing)}</b>
                </span>
                <span className="inline-flex items-center gap-1.5">
                  <span className="h-2 w-2 bg-line" aria-hidden="true" />可领取{' '}
                  <b className="num font-medium text-ink">{fmtInt(todo)}</b>
                </span>
                <span>
                  共 <b className="num font-medium text-ink">{fmtInt(total)}</b> 篇
                </span>
              </div>
            </div>

            <div className="mt-[21px] border-t border-line pt-[13px]">
              <Link
                to="/join?section=bounty"
                className="flex items-center justify-between gap-3 text-sm transition-colors hover:text-ink"
              >
                <span className="inline-flex items-center gap-1.5">
                  赏金榜 · 去加入页领题 <ArrowRight size={14} aria-hidden="true" />
                </span>
                <span className="num text-xs text-dim">
                  待领 <b className="font-medium text-ink">{fmtInt(todo)}</b>
                </span>
              </Link>

              <Link
                to="/lean"
                className="mt-2 flex items-center justify-between gap-3 text-sm text-dim transition-colors hover:text-ink"
              >
                <span className="inline-flex items-center gap-1.5">
                  Lean 命题 · 形式化与证明进度 <ArrowRight size={14} aria-hidden="true" />
                </span>
              </Link>
            </div>

            <div className="mt-3 text-[12px] text-dim">
              数据更新 <span className="num text-ink">{str(ov.updated) || '—'}</span>
            </div>
          </aside>
        }
      />

      <div className="wrap">
        <Section
          id="confirmed"
          title="最新 Lean 确认"
          actions={<Link to="/findings" className="link-quiet text-sm">全部问题与证据 →</Link>}
        >
          {loading && !data.findings ? (
            <Skeleton rows={2} height={96} />
          ) : findings.length ? (
            findings.slice(0, 2).map((f) => (
              <FindingRow key={f.paper} finding={f} title={titles[f.paper] || str(f.paper_title) || str(f.title) || f.paper} />
            ))
          ) : (
            <p className="text-[15px] text-dim">还没有经 Lean 确认的问题。</p>
          )}
        </Section>

        <Section
          id="directions"
          title="方向进度"
          hint={<span>按方向看审计池 · 领题与复制 prompt 在加入页</span>}
          actions={<Link to="/join" className="link-quiet text-sm">去加入页 →</Link>}
        >
          {loading && !data.directions ? (
            <Skeleton rows={3} height={56} />
          ) : dirs.length ? (
            <div className="grid gap-px bg-line md:grid-cols-2">
              {dirRows.map(({ d, audited, open, issues, doing }) => (
                <DirectionRow key={d.id} direction={d} audited={audited} open={open} issues={issues} doing={doing} />
              ))}
            </div>
          ) : (
            <p className="text-[15px] text-dim">方向数据未加载。</p>
          )}
        </Section>

        <Section
          id="desk-ai"
          title="审计台 AI 待办"
          hint={<span>大家交上来、排着等审计台 AI 处理的活 · 点一行看是哪几件</span>}
          actions={<Link to="/lean" className="link-quiet text-sm">Lean 命题 →</Link>}
        >
          <AiTodoPanel ready={!loading} />
        </Section>
      </div>
    </div>
  )
}

function FindingRow({ finding, title }: { finding: Finding; title: string }) {
  return (
    <article className="border-b border-line py-5 first:border-t">
      <div className="flex flex-wrap items-center gap-x-3 gap-y-1">
        <span className="num text-xs text-dim">{finding.paper}</span>
        <Tag tag={{ label: 'Lean 确认', tone: 'vermilion' }} />
        <Link className="link-quiet ml-auto shrink-0 text-sm" to={`/results?paper=${encodeURIComponent(finding.paper)}`}>
          证据与详情 →
        </Link>
      </div>
      <h3 className="mt-2 display min-w-0 text-lg md:text-xl">
        <PaperLink id={finding.paper} title={title} marker />
      </h3>
      <p className="mt-2 line-clamp-2 max-w-[68ch] text-[15px] leading-7 text-dim">
        <MathText text={finding.text} />
      </p>
    </article>
  )
}

function DirectionRow({
  direction,
  audited,
  open,
  issues,
  doing,
}: {
  direction: Direction
  audited: number
  open: number
  issues: number
  doing: string[]
}) {
  const total = audited + open
  const value = total > 0 ? Math.round((100 * audited) / total) : 0
  return (
    <div className="flex flex-col gap-2 bg-bg px-4 py-4">
      <div className="flex min-w-0 items-center gap-x-3">
        <span className="h-2.5 w-2.5 shrink-0" style={{ background: direction.color || 'var(--vermilion)' }} aria-hidden="true" />
        <h3 className="min-w-0 flex-1 truncate font-serif text-base font-black">{direction.name}</h3>
        {issues > 0 && <span className="num shrink-0 text-xs text-vermilion">问题 {fmtInt(issues)}</span>}
        <Link
          to={`/join?branch=${encodeURIComponent(direction.id)}`}
          className="ml-1 inline-flex shrink-0 items-center gap-1 text-sm text-mineral hover:underline"
        >
          领一篇 <ArrowRight size={13} />
        </Link>
      </div>
      <div className="flex min-w-0 flex-wrap items-center gap-x-3 gap-y-2">
        <div
          role="progressbar"
          aria-valuemin={0}
          aria-valuemax={100}
          aria-valuenow={value}
          aria-label={direction.name + '审计进度'}
          className="h-1.5 min-w-16 flex-1 bg-[var(--surface-2)]"
        >
          <span className="block h-full bg-mineral" style={{ width: value + '%' }} />
        </div>
        <span className="num shrink-0 whitespace-nowrap text-xs text-dim">
          待领 <b className="font-medium text-ink">{fmtInt(open)}</b> / 已审{' '}
          <b className="font-medium text-ink">{fmtInt(audited)}</b>
        </span>
        <span
          className="ml-auto flex min-w-0 items-center gap-1.5 text-xs text-dim"
          title={doing.length ? doing.join('、') : undefined}
          aria-label={doing.length ? doing.map((u) => '@' + u).join('、') + ' 在做' : '还没人在做'}
        >
          {doing.length ? (
            <>
              <span className="flex -space-x-1" aria-hidden="true">
                {doing.slice(0, 3).map((user) => (
                  <Avatar key={user} user={user} size={20} />
                ))}
              </span>
              <span className="whitespace-nowrap" aria-hidden="true">{doing.length} 人在做</span>
            </>
          ) : (
            <span className="whitespace-nowrap">还没人在做</span>
          )}
        </span>
      </div>
    </div>
  )
}