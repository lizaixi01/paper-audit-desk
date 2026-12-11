import { cx } from '../lib/cx'

export default function Readout({
  value,
  label,
  tone = 'default',
  className = '',
}: {
  value: React.ReactNode
  label: string
  tone?: 'default' | 'vermilion' | 'mineral' | 'amber'
  className?: string
}) {
  const color =
    tone === 'vermilion' ? 'text-vermilion' : tone === 'mineral' ? 'text-mineral' : tone === 'amber' ? 'text-amber' : 'text-ink'
  return (
    <div className={cx('readout', className)}>
      <div className={cx('num text-[clamp(1.7rem,3vw,2.5rem)] font-medium leading-none', color)}>{value}</div>
      <div className="mt-2 text-xs leading-5 text-dim">{label}</div>
    </div>
  )
}
