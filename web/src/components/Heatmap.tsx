import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import { fmtScore, type HeatCell, type HeatModel } from '../lib/activity'

const LEGEND = [0, 1, 2, 3, 4]

/**
 * 过去一年得分热力图：53 列 × 7 天，周一在最上，最右一列是本周。
 * 浏览器自带的 title 要停一秒多才出、手机上不出，所以自己画提示：
 * 悬停、点击、键盘聚焦时显示，容器滚动或指针移出时隐藏；初始滚到最右，先看本周。
 * 格子只带 data-*，事件在容器上委托，不给 371 个格子各挂一套监听。
 */
export default function Heatmap({ user, heat }: { user: string; heat: HeatModel }) {
  const scrollRef = useRef<HTMLDivElement | null>(null)
  const tipRef = useRef<HTMLDivElement | null>(null)
  const [hit, setHit] = useState<{ cell: HeatCell; rect: DOMRect } | null>(null)

  const byDate = useMemo(() => new Map(heat.cells.map((c) => [c.date, c])), [heat.cells])

  const hideTip = useCallback(() => setHit(null), [])

  const showTip = useCallback((cell: HeatCell, el: Element) => {
    setHit({ cell, rect: el.getBoundingClientRect() })
  }, [])

  /** 事件委托：从事件目标往上找带 data-date 的格子。 */
  const showFrom = useCallback(
    (target: EventTarget | null) => {
      const el = target instanceof Element ? target.closest<HTMLElement>('[data-date]') : null
      if (!el) return
      const cell = byDate.get(el.dataset.date || '')
      if (cell) showTip(cell, el)
    },
    [byDate, showTip],
  )

  // 先看本周，再往左翻历史；换人时把上一个人的提示收掉。
  useEffect(() => {
    const el = scrollRef.current
    if (el) el.scrollLeft = el.scrollWidth
    setHit(null)
  }, [heat])

  // 提示框是 fixed 定位：渲染后按真实宽高收进视口，贴边也不被裁。
  useLayoutEffect(() => {
    const el = tipRef.current
    if (!el || !hit) return
    const w = el.offsetWidth
    const h = el.offsetHeight
    const left = Math.max(4, Math.min(window.innerWidth - w - 4, hit.rect.left + hit.rect.width / 2 - w / 2))
    const top = hit.rect.top - h - 6 < 0 ? hit.rect.bottom + 6 : hit.rect.top - h - 6
    el.style.left = left + 'px'
    el.style.top = top + 'px'
  }, [hit])

  // 页面竖着滚走了，提示框还钉在原处会跟格子脱开，滚了就收。
  useEffect(() => {
    if (!hit) return
    const hide = () => setHit(null)
    window.addEventListener('scroll', hide, { passive: true })
    return () => window.removeEventListener('scroll', hide)
  }, [hit])

  /** 键盘用户：逐格 371 个 tab 停靠点不现实，整个热力图算一个停靠点，聚焦时看今天那格。 */
  const focusTip = useCallback(() => {
    const today = heat.cells[heat.cells.length - 1]
    if (!today) return
    const el = scrollRef.current?.querySelector<HTMLElement>('[data-date="' + today.date + '"]')
    if (el) showTip(today, el)
  }, [heat.cells, showTip])

  // 371 个格子与 hover 无关：复用同一批元素，鼠标移动只重渲染提示框。
  const cellNodes = useMemo(
    () =>
      heat.cells.map((cell) => (
        <i
          key={cell.date}
          className={'heat-cell heat-l' + cell.level}
          data-date={cell.date}
          data-level={cell.level}
          data-points={cell.v}
        />
      )),
    [heat.cells],
  )

  const note =
    '得分 ' + heat.activeDays + ' 天' +
    (heat.max > 0 ? '，单日最高 ' + fmtScore(heat.max) + ' 分' : '') +
    ' · 鼠标移到格子上（手机点一下）看当天得分'

  return (
    // 卡片按热力图的宽度收（1440 下 53 列约 780px），整宽会在右侧留一大片空白，
    // 说明与图例也会被 justify-between 拉到两头显得不相干；窄屏由 max-w-full 兜回整宽并在卡片内横滚。
    <div className="w-fit max-w-full border border-line bg-surface p-4 pb-3">
      <div ref={scrollRef} className="heat-scroll" onScroll={hideTip}>
        <div className="heat-wrap">
          <div className="heat-months" aria-hidden="true">
            {heat.months.map((m) => (
              <span key={m.col} style={{ gridColumn: m.col + 1 }}>{m.label}</span>
            ))}
          </div>
          <div className="heat-days" aria-hidden="true">
            <span>周一</span>
            <span />
            <span>周三</span>
            <span />
            <span>周五</span>
            <span />
            <span />
          </div>
          <div
            className="heat-grid"
            role="img"
            tabIndex={0}
            data-heat
            aria-label={'@' + user + ' 过去一年得分热力图，共 ' + fmtScore(heat.total) + ' 分'}
            onMouseOver={(event) => showFrom(event.target)}
            onClick={(event) => showFrom(event.target)}
            onPointerLeave={hideTip}
            onFocus={focusTip}
            onBlur={hideTip}
          >
            {cellNodes}
          </div>
          {/* 读屏用户聚焦热力图时也能听到当天分数（tooltip 本身是 aria-hidden）。 */}
          <span className="sr-only" role="status" aria-live="polite">
            {hit?.cell.label || ''}
          </span>
        </div>
      </div>

      <div className="mt-3 flex flex-wrap items-center justify-between gap-x-4 gap-y-2 text-xs text-dim">
        <span>{note}</span>
        <span className="flex items-center gap-[3px]" aria-hidden="true">
          <span className="mr-0.5">少</span>
          {LEGEND.map((level) => (
            <span key={level} className={'heat-l' + level + ' block h-[11px] w-[11px] rounded-[2px]'} />
          ))}
          <span className="ml-0.5">多</span>
        </span>
      </div>

      {hit && (
        <div ref={tipRef} className="heat-tip" aria-hidden="true">{hit.cell.label}</div>
      )}
    </div>
  )
}
