import type { FindingChecks } from '../lib/types'
import { bool } from '../lib/format'

const STEPS: Array<[keyof FindingChecks, string]> = [
  ['lean', 'Lean 证伪'],
  ['version', '核对 arXiv 最新版'],
  ['human', '人工核实'],
  ['author', '联系作者'],
]

export default function EvidenceStrip({ checks, className = '' }: { checks?: FindingChecks; className?: string }) {
  return (
    <ul className={'flex flex-wrap gap-x-4 gap-y-1.5 ' + className} aria-label="核实进度">
      {STEPS.map(([key, label]) => {
        const on = bool(checks?.[key])
        return (
          <li key={key} className={'flex items-center gap-1.5 text-[12px] ' + (on ? 'text-ink' : 'text-dim')}>
            <span aria-hidden="true" className={'inline-block h-2 w-2 border ' + (on ? 'border-mineral bg-mineral' : 'border-line')} />
            <span>{label}</span>
          </li>
        )
      })}
    </ul>
  )
}
