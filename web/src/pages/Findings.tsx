import { useEffect, useMemo, useState } from 'react'
import { Link, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { fmtInt, str, term } from '../lib/format'
import PageHero from '../components/PageHero'
import HeroReadouts from '../components/HeroReadouts'
import Tag from '../components/Tag'
import SearchInput from '../components/SearchInput'
import Pagination from '../components/Pagination'
import EvidenceStrip from '../components/EvidenceStrip'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import MathText from '../components/MathText'
import PaperLink from '../components/PaperLink'
import { AUDIT_STANDARD, arxivUrl, disputeUrl, issueUrl } from '../lib/site'

const LEAN_TAGS: Record<string, { label: string; tone: 'vermilion' | 'amber' | 'mineral' | 'neutral' }> = {
  queued: { label: '排队等 Lean 核实', tone: 'amber' },
  in_progress: { label: 'Lean 核实中', tone: 'amber' },
  lean_confirmed: { label: 'Lean 确认', tone: 'vermilion' },
  claim_holds: { label: '原结论成立，线索不成立', tone: 'neutral' },
  formalisations_disagree: { label: '两份形式化不一致', tone: 'amber' },
  formalisation_gap: { label: '反例落在论文没打算覆盖的情形', tone: 'neutral' },
  unformalisable: { label: '暂时无法形式化', tone: 'neutral' },
  not_formalised: { label: '未能形式化', tone: 'neutral' },
}

export default function Findings() {
  const { data, loading, error, retry } = useData(
    ['findings', 'lean_queue', 'claims', 'tasks', 'papers', 'overview'],
    ['findings', 'lean_queue'],
  )
  const [params] = useSearchParams()
  const paperParam = params.get('paper') || ''
  const [q, setQ] = useState('')
  const [page, setPage] = useState(1)
  const [openMap, setOpenMap] = useState<Record<string, boolean>>({})

  useEffect(() => {
    if (!paperParam) return
    setOpenMap((m) => ({ ...m, [paperParam]: true }))
    const t = setTimeout(() => {
      document.getElementById('paper-' + paperParam)?.scrollIntoView({ block: 'start' })
    }, 60)
    return () => clearTimeout(t)
  }, [paperParam])

  const view = useMemo(() => {
    const titles: Record<string, string> = {}
    ;[...(data.tasks || []), ...(data.papers || [])].forEach((p) => { titles[p.id] = str(p.title) })
    const findings = data.findings || []
    const queue = data.lean_queue || []
    const known = new Set(findings.map((f) => f.paper))

    const confirmed = [
      ...findings.map((f) => ({
        kind: 'finding' as const,
        paper: f.paper,
        title: str(f.paper_title || titles[f.paper] || f.title),
        text: str(f.text),
        checks: f.checks,
        script: f.script,
        source: f.source,
        ref: f.ref,
        issue: f.issue,
        label: '',
        users: [] as string[],
      })),
      ...queue
        .filter((x) => x.lean?.status === 'lean_confirmed' && !known.has(x.paper))
        .map((x) => ({
          kind: 'lean' as const,
          paper: x.paper,
          title: titles[x.paper] || '',
          text: str(x.lean?.detail),
          checks: x.lean?.checks,
          script: undefined,
          source: 'desk',
          ref: undefined,
          issue: undefined,
          label: str(x.label),
          users: x.users || [],
        })),
    ]

    const leads = queue.filter((x) => ['queued', 'in_progress'].includes(str(x.lean?.status)))
    const byPaper = new Map<string, { paper: string; items: typeof leads; users: Set<string> }>()
    leads.forEach((x) => {
      let g = byPaper.get(x.paper)
      if (!g) { g = { paper: x.paper, items: [], users: new Set() }; byPaper.set(x.paper, g) }
      g.items.push(x)
      ;(x.users || []).forEach((u) => g.users.add(u))
    })
    const groups = [...byPaper.values()].sort((a, b) => b.items.length - a.items.length || a.paper.localeCompare(b.paper))
    const queued = leads.filter((x) => x.lean?.status === 'queued').length
    const running = leads.filter((x) => x.lean?.status === 'in_progress').length
    return { titles, confirmed, leads, groups, queued, running }
  }, [data])

  const { titles, confirmed, leads, groups, queued, running } = view

  const filteredGroups = useMemo(() => {
    const query = term(q)
    if (!query) return groups
    return groups.filter((g) => [g.paper, titles[g.paper] || '', ...g.items.map((x) => str(x.label))].join(' ').toLowerCase().includes(query))
  }, [groups, q, titles])

  const dash = (n: number) => (loading && !data.lean_queue ? '—' : fmtInt(n))

  const pageSize = 20
  const pages = Math.max(1, Math.ceil(filteredGroups.length / pageSize))
  const current = Math.min(page, pages)
  const pageRows = filteredGroups.slice((current - 1) * pageSize, current * pageSize)

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}
      <PageHero
        title="问题与证据"
        lede={
          <>
            只放 Lean 证伪、独立第二版证明等价、过了自动关卡的问题（
            <a className="link-quiet" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准</a>
            {' '}L2 级）。还没有人工逐条核实，也还没有联系作者，不是最终结论；有异议请
            <a className="link-quiet" href={disputeUrl()} target="_blank" rel="noreferrer">开 issue 提出</a>。
          </>
        }
        aside={
          <HeroReadouts
            label="问题与线索读数"
            items={[
              { value: dash(confirmed.length), label: '篇 Lean 确认有问题', tone: 'vermilion' },
              { value: dash(groups.length), label: '篇有历史线索待核实' },
              { value: dash(queued), label: '条排队等 Lean 核实', tone: 'amber' },
              { value: dash(running), label: '条 Lean 核实中', tone: 'amber' },
            ]}
          />
        }
      />

      <div className="wrap">
        {/* 两个子区块用与 Section 相同的头部语法：标题 + 右对齐 meta，底边一条细线 */}
        <section className="pt-[34px] md:pt-[55px]" aria-labelledby="lean-confirmed-title">
          <div className="flex flex-wrap items-end justify-between gap-x-[34px] gap-y-2 border-b border-line pb-[13px]">
            <h2 id="lean-confirmed-title" className="display text-2xl md:text-3xl">Lean 确认的问题</h2>
            <div className="flex flex-wrap items-center gap-3 text-sm text-dim">
              <span><span className="num">{confirmed.length}</span> 篇</span>
            </div>
          </div>

          <div className="mt-[21px]">
            {loading && !data.findings ? <Skeleton rows={4} height={56} /> : confirmed.length ? (
              <div className="space-y-2">
                {confirmed.map((f) => (
                  <details
                    key={f.paper + f.kind}
                    id={'paper-' + f.paper}
                    open={openMap[f.paper] ?? false}
                    onToggle={(e) => setOpenMap((m) => ({ ...m, [f.paper]: (e.target as HTMLDetailsElement).open }))}
                    className="group border border-line bg-surface"
                  >
                    <summary className="flex cursor-pointer list-none flex-wrap items-center gap-x-4 gap-y-1.5 px-4 py-3 transition-colors hover:bg-surface-2">
                      <span className="num text-xs text-dim">{f.paper}</span>
                      <span className="min-w-0 flex-1 font-serif text-base font-black max-sm:order-last max-sm:basis-full">
                        <PaperLink id={f.paper} title={f.title} marker />
                      </span>
                      <Tag tag={{ label: 'Lean 确认', tone: 'vermilion' }} className="max-sm:ml-auto" />
                    </summary>
                    <div className="border-t border-line px-4 py-4">
                      {f.kind === 'lean' && f.label && (
                        <p className="mb-2 text-sm leading-7 text-dim">线索结论：<MathText text={f.label} /></p>
                      )}
                      <p className="text-[15px] leading-7"><MathText text={f.text} /></p>
                      <div className="mt-3"><EvidenceStrip checks={f.checks} /></div>
                      <div className="mt-[13px] flex flex-wrap items-center gap-x-4 gap-y-2 text-sm">
                        {f.kind === 'finding' ? (
                          f.source === 'desk'
                            ? <span className="text-dim">本仓库 Lean 流程 · <span className="num">{f.ref}</span> 冻结后被证伪</span>
                            : <span className="text-dim">早期结果：维护者用内部流水线做的 Lean 证伪，证明文件不在本仓库</span>
                        ) : (
                          <span className="text-dim">线索来自 {(f.users || []).map((u) => '@' + u).join('、')}（交叉一致）</span>
                        )}
                        {f.script && <a className="link-quiet" href={`${import.meta.env.BASE_URL}scripts/${encodeURIComponent(f.script)}`} target="_blank" rel="noreferrer">验算脚本 ↗</a>}
                        {f.issue && <a className="link-quiet" href={issueUrl(f.issue)} target="_blank" rel="noreferrer">证伪 #{f.issue} ↗</a>}
                        <a className="link-quiet" href={arxivUrl(f.paper)} target="_blank" rel="noreferrer">论文 ↗</a>
                        <Link className="link-quiet" to={`/results?paper=${encodeURIComponent(f.paper)}`}>详情 →</Link>
                      </div>
                    </div>
                  </details>
                ))}
              </div>
            ) : (
              <p className="text-sm text-dim">还没有经 Lean 确认的问题。</p>
            )}
          </div>
        </section>

        <details className="group pt-[34px] md:pt-[55px]">
          <summary className="flex cursor-pointer list-none flex-wrap items-end justify-between gap-x-[34px] gap-y-2 border-b border-line pb-[13px] transition-colors hover:bg-surface-2">
            <h2 className="display text-2xl md:text-3xl">历史线索 · 待 Lean 形式化</h2>
            <span className="flex flex-wrap items-center gap-3 text-sm text-dim">
              <span>
                <span className="num">{filteredGroups.length}</span> 篇 · <span className="num">{leads.length}</span> 条 · 排队 <span className="num">{queued}</span> · 核实中 <span className="num">{running}</span>
              </span>
              <span className="group-open:hidden">展开 ↓</span>
              <span className="hidden group-open:inline">收起 ↑</span>
            </span>
          </summary>

          <div className="mt-[21px]">
            <p className="max-w-3xl text-sm leading-7 text-dim">
              2026-12-10 之前用 Python 脚本查出的可疑结论，只是线索，不代表论文有错；要用 Lean 重新走一遍流程才算数。
            </p>
            <p className="mt-1.5 max-w-3xl text-sm leading-7 text-dim">
              L0 线索 · L1 交叉一致 · L2 Lean 确认 · L3 人工核实 · L4 作者回应；本站「确认」只用于 L2 及以上。
              <a className="link-quiet ml-1" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准 ↗</a>
            </p>

            <SearchInput value={q} onChange={(v) => { setQ(v); setPage(1) }} label="搜索历史线索" placeholder="搜索论文编号、标题或结论" className="mt-5 max-w-md" />

            {loading && !data.lean_queue ? <div className="mt-5"><Skeleton rows={5} /></div> : pageRows.length ? (
              <div className="mt-[13px] space-y-2">
                {pageRows.map((g) => {
                  const queuedCount = g.items.filter((x) => x.lean?.status === 'queued').length
                  const runningCount = g.items.filter((x) => x.lean?.status === 'in_progress').length
                  const badge = runningCount ? (queuedCount ? `${queuedCount} 排队 · ${runningCount} 核实中` : `${runningCount} 条核实中`) : `${queuedCount} 条排队`
                  return (
                    <details key={g.paper} className="border border-line bg-surface">
                      <summary className="flex cursor-pointer list-none flex-wrap items-center gap-x-4 gap-y-1.5 px-4 py-3 transition-colors hover:bg-surface-2">
                        <span className="num text-xs text-dim">{g.paper}</span>
                        <span className="min-w-0 flex-1 font-serif text-base font-black max-sm:order-last max-sm:basis-full">
                          <PaperLink id={g.paper} title={titles[g.paper] || ''} marker />
                          {g.items.length > 1 && <span className="ml-2 font-sans text-xs font-normal text-dim">· {g.items.length} 条</span>}
                        </span>
                        <Tag tag={{ label: badge, tone: 'amber' }} className="max-sm:ml-auto" />
                      </summary>
                      <div className="border-t border-line px-4 py-3">
                        <p className="text-xs text-dim">{[...g.users].map((u) => '@' + u).join('、')} 在 Python 时期各自独立判 fail；这只是历史线索，不代表论文有错。</p>
                        <ul className="mt-2 space-y-1.5 text-sm">
                          {g.items.map((x) => {
                            const st = LEAN_TAGS[str(x.lean?.status)] || { label: str(x.lean?.status), tone: 'neutral' as const }
                            return (
                              <li key={x.id} className="flex flex-wrap items-center gap-2">
                                <MathText text={x.label} className="text-ink" />
                                <Tag tag={st} />
                                <span className="text-xs text-dim">参与者标注：{str(x.severity) || '未标注'}</span>
                                {x.issues?.length ? <span className="text-xs text-dim">· {(x.issues || []).map((n) => <a key={n} className="link-quiet" href={issueUrl(n)} target="_blank" rel="noreferrer">#{n}</a>)}</span> : null}
                              </li>
                            )
                          })}
                        </ul>
                        <div className="mt-3 flex flex-wrap gap-4 text-sm">
                          <a className="link-quiet" href={arxivUrl(g.paper)} target="_blank" rel="noreferrer">论文 ↗</a>
                          <Link className="link-quiet" to={`/results?paper=${encodeURIComponent(g.paper)}`}>详情 →</Link>
                          <Link className="link-quiet" to="/join">用 Lean 形式化 →</Link>
                        </div>
                      </div>
                    </details>
                  )
                })}
              </div>
            ) : (
              <p className="mt-5 text-sm text-dim">没有匹配的历史线索。</p>
            )}
            <Pagination page={current} pages={pages} onChange={setPage} total={filteredGroups.length} unit="篇" />
          </div>
        </details>
      </div>
    </div>
  )
}
