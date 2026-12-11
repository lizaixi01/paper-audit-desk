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
      {/* 黄金比例：列宽 φ:1，间距取 φ 数列 13 / 21 / 34 / 55 / 89 px */}
      <div className={`wrap relative py-[55px] md:py-[89px] ${aside ? 'grid gap-[34px] lg:grid-cols-[1.618fr_1fr] lg:items-center lg:gap-[55px]' : ''}`}>
        <div className={aside ? '' : 'lg:max-w-[61.8%]'}>
          <h1 className="display text-[clamp(2rem,4.2vw,3.4rem)]">{title}</h1>
          <p className="mt-[21px] max-w-3xl text-pretty text-base leading-8 text-dim">{lede}</p>
          {actions && <div className="mt-[34px] flex flex-wrap items-center gap-[13px]">{actions}</div>}
        </div>
        {aside && <div className="w-full">{aside}</div>}
      </div>
    </section>
  )
}
