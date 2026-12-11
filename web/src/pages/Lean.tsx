import { useMemo } from 'react'
import { useData } from '../lib/useData'
import { fmtInt, str } from '../lib/format'
import { leanKpis } from '../lib/lean'
import HeroReadouts from '../components/HeroReadouts'
import PageHero from '../components/PageHero'
import ErrorBar from '../components/ErrorBar'
import LeanPropositions from '../components/LeanPropositions'
import { LEAN_PROCESS } from '../lib/site'

export default function Lean() {
  const { data, loading, error, retry } = useData(['lean', 'tasks', 'papers'], ['lean'])

  const titles = useMemo(() => {
    const map: Record<string, string> = {}
    ;[...(data.tasks || []), ...(data.papers || [])].forEach((paper) => { map[paper.id] = str(paper.title) })
    return map
  }, [data.tasks, data.papers])

  const kpis = useMemo(() => leanKpis(data.lean), [data.lean])
  const v = (n: number) => (loading && !data.lean ? '—' : fmtInt(n))

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}

      <PageHero
        title={<>Lean 命题</>}
        lede={<>参与者把论文结论写成 Lean 命题，审核冻结后任何人都可以证明或证伪，CI 在断网沙箱里编译、内核判定。这里列出全部形式化、每条命题的状态与跳过的结论。</>}
        actions={
          <a className="link-quiet text-sm" href={LEAN_PROCESS} target="_blank" rel="noreferrer">
            流程说明 ↗
          </a>
        }
        aside={
          <HeroReadouts
            label="Lean 命题读数"
            items={[
              { value: v(kpis.forms), label: '份形式化' },
              { value: v(kpis.frozen), label: '条已冻结待证', tone: 'amber' },
              { value: v(kpis.proved), label: '条 Lean 证明成立', tone: 'mineral' },
              { value: v(kpis.done), label: '条 Lean 确认有问题', tone: 'vermilion' },
            ]}
          />
        }
      />

      <div className="wrap">
        <LeanPropositions lean={data.lean} titles={titles} loading={loading && !data.lean} heading={false} showKpis={false} />
      </div>
    </div>
  )
}
