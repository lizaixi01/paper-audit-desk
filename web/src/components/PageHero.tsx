export default function PageHero({
  title,
  lede,
  actions,
  aside,
}: {
  title: React.ReactNode
  lede: React.ReactNode
  actions?: React.ReactNode
  aside?: React.ReactNode
}) {
  return (
    <section className="relative overflow-hidden border-b border-line">
      <div className={`wrap relative py-16 md:py-20 ${aside ? 'grid gap-10 lg:grid-cols-[1.25fr_0.75fr] lg:items-end' : ''}`}>
        <div className={aside ? '' : 'max-w-3xl'}>
          <h1 className="display text-[clamp(2rem,4.2vw,3.4rem)]">{title}</h1>
          <p className="mt-6 max-w-3xl text-pretty text-base leading-8 text-dim">{lede}</p>
          {actions && <div className="mt-8 flex flex-wrap items-center gap-3">{actions}</div>}
        </div>
        {aside && <div className="justify-self-start lg:justify-self-end">{aside}</div>}
      </div>
    </section>
  )
}
