import { cx } from '../lib/cx'

export default function Section({
  id,
  title,
  hint,
  actions,
  children,
  className = '',
}: {
  id?: string
  title: React.ReactNode
  hint?: React.ReactNode
  actions?: React.ReactNode
  children: React.ReactNode
  className?: string
}) {
  return (
    <section id={id} className={cx('py-[34px] md:py-[55px]', className)} aria-labelledby={id ? id + '-title' : undefined}>
      <div className="mb-[21px] flex flex-wrap items-baseline justify-between gap-x-[34px] gap-y-2 border-b border-line pb-[13px]">
        <div className="min-w-0">
          <h2 id={id ? id + '-title' : undefined} className="display text-2xl md:text-3xl">
            {title}
          </h2>
        </div>
        <div className="flex flex-wrap items-baseline gap-x-4 gap-y-1 text-pretty text-xs text-dim">
          {hint != null && <span className="min-w-0">{hint}</span>}
          {actions != null && <span className="ml-auto flex flex-wrap items-center gap-3 text-base">{actions}</span>}
        </div>
      </div>
      {children}
    </section>
  )
}
