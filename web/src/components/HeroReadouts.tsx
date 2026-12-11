import Readout from './Readout'

export interface HeroReadoutItem {
  value: React.ReactNode
  label: string
  tone?: 'default' | 'vermilion' | 'mineral' | 'amber'
}

/** 首屏右栏读数面板：和概览页同一套框线与 φ 数列间距（21 内边距、13 格距）。 */
export default function HeroReadouts({
  label,
  items,
  footer,
}: {
  label: string
  items: HeroReadoutItem[]
  footer?: React.ReactNode
}) {
  return (
    <aside className="w-full border border-line bg-surface p-[21px]" aria-label={label}>
      <div className="grid grid-cols-2 gap-[13px]">
        {items.map((it) => (
          <Readout key={it.label} value={it.value} label={it.label} tone={it.tone} />
        ))}
      </div>
      {footer && <div className="mt-[21px] border-t border-line pt-[13px] text-[12px] text-dim">{footer}</div>}
    </aside>
  )
}
