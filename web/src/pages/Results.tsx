import { useMemo, useState } from 'react'
import { Link, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { str } from '../lib/format'
import { LEAN_PROCESS } from '../lib/site'
import PageHero from '../components/PageHero'
import ErrorBar from '../components/ErrorBar'
import LeanPropositions from '../components/LeanPropositions'
import ArchiveList from '../components/ArchiveList'

/**
 * 论文：每篇论文写成了哪些 Lean 命题、每条现在的状态（原「Lean 命题」页），
 * 下面折叠着停收前的旧流程档案（原「论文」页）。?paper=编号 在 Lean 列表里搜这篇；
 * 这篇没有 Lean 时给一个按钮打开旧档案里的报告（?archive=编号）。
 */
export default function Results() {
  const { data, loading, error, retry } = useData(['lean', 'tasks', 'papers'], ['lean'])
  const [params, setParams] = useSearchParams()
  const paper = params.get('paper') || ''
  const archiveId = params.get('archive')
  const [archiveOpen, setArchiveOpen] = useState(false)

  const titles = useMemo(() => {
    const map: Record<string, string> = {}
    ;[...(data.tasks || []), ...(data.papers || [])].forEach((p) => { map[p.id] = str(p.title) })
    return map
  }, [data.tasks, data.papers])

  const hasLean = useMemo(
    () => !paper || Object.values(data.lean?.forms || {}).some((f) => f.paper === paper),
    [data.lean, paper],
  )
  const inArchive = !!paper && (data.papers || []).some((p) => p.id === paper)

  const openArchive = (id: string) =>
    setParams((p) => { const n = new URLSearchParams(p); n.set('archive', id); return n })

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}

      <PageHero
        title={<>论文</>}
        lede={
          <>
            每篇论文写成了哪些 Lean 命题，每条现在是什么状态。点一份展开看每条命题；搜论文编号能直接找到这篇。
          </>
        }
        actions={
          <a className="link-quiet text-sm" href={LEAN_PROCESS} target="_blank" rel="noreferrer">
            流程说明 ↗
          </a>
        }
      />

      <div className="wrap">
        {paper && !loading && !hasLean && (
          <div className="mt-10 border border-line bg-surface px-4 py-4 text-sm leading-7">
            <span className="num">{paper}</span> 还没有人写成 Lean。
            {inArchive ? (
              <button type="button" className="link-quiet ml-2" onClick={() => openArchive(paper)}>
                看它在旧流程档案里的报告 →
              </button>
            ) : (
              <Link className="link-quiet ml-2" to="/join?section=bounty">去加入页领这篇 →</Link>
            )}
          </div>
        )}

        <LeanPropositions
          lean={data.lean}
          titles={titles}
          loading={loading && !data.lean}
          heading={false}
          initialQuery={paper}
        />

        {/* 折叠的整页区块：和问题页「历史线索」同一套页级 disclosure（h2 + 底边细线 + 展开/收起）。 */}
        <details
          id="archive"
          className="group pt-10 md:pt-16"
          open={archiveOpen}
          onToggle={(e) => setArchiveOpen((e.currentTarget as HTMLDetailsElement).open)}
        >
          <summary className="flex cursor-pointer list-none flex-wrap items-baseline justify-between gap-x-8 gap-y-2 border-b border-line pb-4 transition-colors hover:bg-surface-2">
            <h2 className="display min-w-0 text-2xl md:text-3xl">旧流程档案</h2>
            <span className="flex flex-wrap items-baseline gap-x-4 gap-y-1 text-xs text-dim">
              <span>2026-12-10 前的 Python 审计，已停收，不算进统计</span>
              <span className="group-open:hidden">展开 ↓</span>
              <span className="hidden group-open:inline">收起 ↑</span>
            </span>
          </summary>
          <div className="mt-6">{archiveOpen && <ArchiveList />}</div>
        </details>
        {/* 档案折叠着也能用 ?archive= 打开某篇的旧报告：只挂抽屉，放在 details 外面免得被藏起来 */}
        {archiveId && !archiveOpen && <ArchiveList showList={false} />}
      </div>
    </div>
  )
}
