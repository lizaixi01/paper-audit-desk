import { useDeferredValue, useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import Section from './Section'
import SearchInput from './SearchInput'
import Pagination from './Pagination'
import Skeleton from './Skeleton'
import Tag from './Tag'
import MathText from './MathText'
import PaperLink from './PaperLink'
import { fmtInt, str } from '../lib/format'
import { arxivUrl, issueUrl, LEAN_PROCESS, newIssueUrl } from '../lib/site'
import {
  leanClaimNotices,
  leanFileUrl,
  leanFormEntries,
  leanFormNotices,
  leanKpis,
  leanStatusTag,
  searchLeanEntries,
  type LeanFormEntry,
} from '../lib/lean'
import type { LeanClaim, LeanData, LeanFormSkipped } from '../lib/types'

const PAGE_SIZE = 20

export default function LeanPropositions({
  lean,
  titles,
  loading = false,
  heading = true,
  title = 'Lean 命题',
  hint = '参与者写成 Lean 的论文结论 · 审计台 AI 审核冻结，形式化者附的反例由 CI 自动判定',
  initialQuery = '',
}: {
  lean?: LeanData | null
  titles: Record<string, string>
  loading?: boolean
  /** 页面自己已有 h1 时传 false，只保留 KPI / 搜索 / 列表。 */
  heading?: boolean
  title?: React.ReactNode
  hint?: React.ReactNode
  /** 深链（?paper=编号）带进来的搜索词；变了就跟着换。 */
  initialQuery?: string
}) {
  const [q, setQ] = useState(initialQuery)
  const [seen, setSeen] = useState(initialQuery)
  if (seen !== initialQuery) {
    setSeen(initialQuery)
    setQ(initialQuery)
  }
  const [page, setPage] = useState(1)
  const query = useDeferredValue(q)
  const kpis = useMemo(() => leanKpis(lean), [lean])
  const entries = useMemo(() => leanFormEntries(lean, titles), [lean, titles])
  const hits = useMemo(() => searchLeanEntries(entries, query), [entries, query])

  const pages = Math.max(1, Math.ceil(hits.length / PAGE_SIZE))
  const current = Math.min(page, pages)
  const pageRows = hits.slice((current - 1) * PAGE_SIZE, current * PAGE_SIZE)

  const body = loading && !lean ? (
    <Skeleton rows={5} height={88} />
  ) : (
    <>
      <div className="grid grid-cols-2 gap-px bg-line sm:grid-cols-4" aria-label="Lean 命题读数">
        <Kpi value={kpis.forms} label="份参与者提交" />
        <Kpi value={kpis.frozen} label="条审核通过、等人证明" tone="amber" />
        <Kpi value={kpis.proved} label="条已证明成立" tone="mineral" />
        <Kpi value={kpis.done} label="条问题已公示" tone="vermilion" />
      </div>

      <SearchInput
        value={q}
        onChange={(v) => {
          setQ(v)
          setPage(1)
        }}
        label="搜索 Lean 命题"
        placeholder="搜索编号、论文号、标题或结论"
        className="mt-5 max-w-md"
      />

      {entries.length ? (
        <>
          {pageRows.length ? (
            <div className="mt-4 border-t border-line">
              {pageRows.map((entry) => (
                <LeanFormRow key={entry.id} entry={entry} lean={lean} />
              ))}
            </div>
          ) : (
            <p className="mt-4 py-6 text-sm text-dim">没有匹配的 Lean 命题。</p>
          )}
          <Pagination page={current} pages={pages} onChange={setPage} total={hits.length} unit="份" />
        </>
      ) : (
        <p className="mt-4 text-sm text-dim">
          还没有 Lean 命题。去<Link className="link-quiet" to="/join">加入页</Link>把 Lean 提示词交给 AI，交第一份形式化。
        </p>
      )}
    </>
  )

  if (!heading) {
    return (
      <section id="lean" aria-label="Lean 命题列表" className="py-10 md:py-16">
        {body}
      </section>
    )
  }

  return (
    <Section
      id="lean"
      title={title}
      hint={<span>{hint}</span>}
      actions={<a className="link-quiet text-sm" href={LEAN_PROCESS} target="_blank" rel="noreferrer">流程说明 ↗</a>}
    >
      {body}
    </Section>
  )
}

function Kpi({ value, label, tone }: { value: number; label: string; tone?: 'amber' | 'mineral' | 'vermilion' }) {
  const color = tone === 'amber' ? 'text-amber' : tone === 'mineral' ? 'text-mineral' : tone === 'vermilion' ? 'text-vermilion' : 'text-ink'
  return (
    <div className="bg-surface px-4 py-3">
      <div className={'num text-xl font-medium ' + color}>{fmtInt(value)}</div>
      <div className="mt-1 text-xs text-dim">{label}</div>
    </div>
  )
}

function LeanFormRow({ entry, lean }: { entry: LeanFormEntry; lean?: LeanData | null }) {
  const skipped = entry.form.skipped || []
  const notices = leanFormNotices(entry.form, entry.allSkipped)
  // 行首编号是这份形式化在 GitHub 上的提交与讨论；论文号、标题都在 arXiv 原文打开。
  // 三处都 stopPropagation：它们是 <summary> 里的链接，不能被当成「展开/收起」。
  const issueLabel = 'GitHub issue #' + entry.issue + '：这份形式化的提交与讨论'
  const paperLabel = '在 arXiv 打开 ' + entry.paper
  return (
    <details className="group border-b border-line">
      {/* 桌面按固定列对齐（编号/论文号/版本/标题/状态），手机折成「编号+论文号+版本+状态tag」一行、标题独占一行。 */}
      <summary className="grid cursor-pointer list-none grid-cols-[4.5rem_6.5rem_2.5rem_minmax(0,1fr)_auto] items-baseline gap-x-3 px-1 py-3 transition-colors hover:bg-surface-2 max-sm:flex max-sm:flex-wrap max-sm:items-baseline max-sm:gap-x-3 max-sm:gap-y-1 [&::-webkit-details-marker]:hidden">
        {entry.issue ? (
          <a
            className="num text-xs text-dim hover:text-ink hover:underline"
            href={issueUrl(entry.issue)}
            target="_blank"
            rel="noreferrer"
            onClick={(e) => e.stopPropagation()}
            title={issueLabel}
            aria-label={issueLabel}
          >
            {entry.id}
          </a>
        ) : (
          <span className="num text-xs text-dim">{entry.id}</span>
        )}
        <a
          className="num text-xs text-dim hover:text-ink hover:underline"
          href={arxivUrl(entry.paper)}
          target="_blank"
          rel="noreferrer"
          onClick={(e) => e.stopPropagation()}
          title={paperLabel}
          aria-label={paperLabel}
        >
          {entry.paper}
        </a>
        {/* 版本格即使为空也占位，否则后面的标题会左移、列对不齐 */}
        <span className="num text-xs text-dim">{entry.version}</span>
        {/* 密集列表不加 ↗：整行可点、标题 hover 下划线已够，箭头会把标题行挤歪。 */}
        <PaperLink
          id={entry.paper}
          title={entry.title}
          className="min-w-0 font-serif text-base font-black text-ink max-sm:order-last max-sm:basis-full max-sm:pt-0.5"
        />
        <Tag tag={entry.tag} className="shrink-0 justify-self-end max-sm:ml-auto" />
      </summary>

      <div className="border-t border-line px-1 py-3">
        {entry.allSkipped ? (
          <SkippedList skipped={skipped} />
        ) : (
          <>
            {entry.claims.length ? (
              <ul className="space-y-3">
                {entry.claims.map((claim) => (
                  <ClaimRow key={claim.id} claim={claim} lean={lean} />
                ))}
              </ul>
            ) : (
              <p className="text-sm text-dim">这份形式化没有可展示的命题。</p>
            )}
            {skipped.length > 0 && (
              <div className="mt-4">
                <h4 className="mb-1.5 text-xs text-dim">跳过的结论 · {skipped.length} 条</h4>
                <SkippedList skipped={skipped} />
              </div>
            )}
          </>
        )}

        <div className="mt-3 flex flex-wrap items-center gap-x-4 gap-y-2 border-t border-line pt-3 text-sm">
          {!entry.allSkipped && (
            <a className="link-quiet" href={leanFileUrl(entry.id)} target="_blank" rel="noreferrer">Lean 文件 ↗</a>
          )}
          {notices.map((notice) => (
            <a
              key={notice.key}
              className="link-quiet"
              href={newIssueUrl(notice.title, notice.body)}
              target="_blank"
              rel="noreferrer"
              title={notice.title}
            >
              {notice.label}
            </a>
          ))}
          <a className="link-quiet" href={arxivUrl(entry.paper)} target="_blank" rel="noreferrer">论文 ↗</a>
        </div>
      </div>
    </details>
  )
}

function ClaimRow({ claim, lean }: { claim: LeanClaim; lean?: LeanData | null }) {
  return (
    <li className="border-b border-line pb-3 last:border-0 last:pb-0">
      <div className="flex flex-wrap items-baseline gap-x-2 gap-y-1">
        <span className="num shrink-0 text-xs text-ink">{claim.id}</span>
        <span className="min-w-0 flex-1 text-sm leading-6 text-ink">
          <MathText text={str(claim.label)} />
        </span>
        <Tag tag={leanStatusTag(claim, lean)} className="shrink-0" />
      </div>
      {claim.plain && (
        <p className="mt-1 text-xs leading-6 text-dim">
          <MathText text={str(claim.plain)} />
        </p>
      )}
      <div className="mt-1 flex flex-wrap items-center gap-x-3 gap-y-1">
        {leanClaimNotices(claim).map((notice) => (
          <a
            key={notice.key}
            className="link-quiet num text-xs"
            href={newIssueUrl(notice.title, notice.body)}
            target="_blank"
            rel="noreferrer"
            title={notice.title}
          >
            {notice.label}
          </a>
        ))}
      </div>
    </li>
  )
}

function SkippedList({ skipped }: { skipped: LeanFormSkipped[] }) {
  return (
    <ul className="space-y-1.5 text-sm leading-7">
      {skipped.map((item, i) => (
        <li key={i}>
          <span className="font-medium text-ink"><MathText text={str(item.label)} /></span>
          <span className="text-dim">：{str(item.why)}</span>
        </li>
      ))}
    </ul>
  )
}
