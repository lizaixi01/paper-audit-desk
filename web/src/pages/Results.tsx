import { useEffect, useMemo, useState } from 'react'
import { useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { str } from '../lib/format'
import { LEAN_PROCESS } from '../lib/site'
import PageHero from '../components/PageHero'
import ErrorBar from '../components/ErrorBar'
import LeanPropositions from '../components/LeanPropositions'
import ArchiveList from '../components/ArchiveList'
import BountyBoard from '../components/BountyBoard'
import { overviewSets } from '../lib/stats'

/**
 * 论文：上面是可领取的论文（赏金榜），下面是每篇已经写成了哪些 Lean 命题、每条现在的状态，
 * 最下面折叠着停收前的旧流程档案。?section=bounty 直落赏金榜；?paper=编号 在 Lean 列表里搜这篇，
 * 这篇没有 Lean 时给一个按钮打开旧档案里的报告（?archive=编号）。
 */
export default function Results() {
  const { data, loading, error, retry } = useData(
    ['lean', 'tasks', 'papers', 'claims', 'directions', 'overview'],
    ['lean', 'tasks', 'claims'],
  )
  const [params, setParams] = useSearchParams()
  const paper = params.get('paper') || ''
  const section = params.get('section') || ''
  const tasks = useMemo(() => data.tasks || [], [data.tasks])
  const claims = useMemo(() => data.claims || {}, [data.claims])
  const dirs = useMemo(() => data.directions || [], [data.directions])
  const sets = useMemo(() => overviewSets(data.overview), [data.overview])

  // HashRouter 下页内锚点要自己滚（scroll-mt 已抵消粘性页头）。
  // 搜某篇（?paper=）时赏金榜在上面挡着，直接滚到已交的形式化。
  const target = section === 'bounty' || section === 'lean' ? section : paper ? 'lean' : ''
  // 外壳换路由时会先滚回顶部（父组件的 effect 在后），所以等一拍再滚。
  useEffect(() => {
    if (!target) return
    const t = setTimeout(() => document.getElementById(target)?.scrollIntoView({ block: 'start' }), 60)
    return () => clearTimeout(t)
  }, [target, data.tasks, data.lean])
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
            上面是<b className="font-semibold text-ink">可以领的论文</b>：挑一篇点「领题 prompt」交给你的 AI。
            下面是已经交上来的形式化：每篇写成了哪些 Lean 命题，每条现在是什么状态。
          </>
        }
        actions={
          <>
            <a
              href="#bounty"
              className="inline-flex items-center gap-2 border border-vermilion bg-vermilion px-4 py-2.5 text-sm font-semibold text-[color:var(--on-vermilion)] transition-colors hover:bg-vermilion/90"
              onClick={(e) => { e.preventDefault(); document.getElementById('bounty')?.scrollIntoView({ block: 'start' }) }}
            >
              领一篇论文 ↓
            </a>
            <a
              href="#lean"
              className="inline-flex items-center gap-2 border border-line px-4 py-2.5 text-sm transition-colors hover:border-dim"
              onClick={(e) => { e.preventDefault(); document.getElementById('lean')?.scrollIntoView({ block: 'start' }) }}
            >
              看已交的形式化 ↓
            </a>
            <a className="link-quiet text-sm" href={LEAN_PROCESS} target="_blank" rel="noreferrer">
              流程说明 ↗
            </a>
          </>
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
              <a
                className="link-quiet ml-2"
                href="#bounty"
                onClick={(e) => { e.preventDefault(); document.getElementById('bounty')?.scrollIntoView({ block: 'start' }) }}
              >
                在下面的赏金榜里领这篇 ↓
              </a>
            )}
          </div>
        )}

        <BountyBoard
          tasks={tasks}
          claims={claims}
          audited={sets.audited}
          directions={dirs}
          title="可领取 · 赏金榜"
          loading={loading && !data.tasks}
          hint={<span>按引用数排，先审知名论文 · 点行尾「领题 prompt」把这一篇交给 AI</span>}
        />

        <LeanPropositions
          lean={data.lean}
          titles={titles}
          loading={loading && !data.lean}
          title="已交的形式化"
          hint="每篇写成了哪些 Lean 命题，审计台 AI 审核冻结，附的反例由 CI 自动判定"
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
