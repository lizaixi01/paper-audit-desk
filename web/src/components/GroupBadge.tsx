import { useEffect, useRef, useState } from 'react'
import { copyText } from './CopyButton'

const QQ_GROUP = '832636034'
const LABEL = '复制 QQ 群号 ' + QQ_GROUP

/**
 * 页头右上角的 QQ 群号。点击复制；文案用不可见 sizer 撑宽，
 * 切到「已复制」时按钮宽度不变，右侧工具区不会跳动。
 */
export default function GroupBadge({ className = '' }: { className?: string }) {
  const [state, setState] = useState<'idle' | 'ok' | 'fail'>('idle')
  const timer = useRef<number | null>(null)

  useEffect(
    () => () => {
      if (timer.current !== null) window.clearTimeout(timer.current)
    },
    [],
  )

  const copy = async () => {
    const ok = await copyText(QQ_GROUP)
    setState(ok ? 'ok' : 'fail')
    if (timer.current !== null) window.clearTimeout(timer.current)
    timer.current = window.setTimeout(() => setState('idle'), 1600)
  }

  const number = (
    <span className="group-badge-lines">
      <span className="group-badge-head">QQ 群</span>
      <span className="num group-badge-num">{QQ_GROUP}</span>
    </span>
  )

  return (
    <button
      type="button"
      onClick={copy}
      aria-label={LABEL}
      title={LABEL}
      className={'tool-chip ' + className}
    >
      <span className="inline-grid leading-none">
        <span
          className="invisible col-start-1 row-start-1 inline-flex items-center gap-1"
          aria-hidden="true"
        >
          {number}
        </span>
        <span className="col-start-1 row-start-1 inline-flex items-center justify-center gap-1">
          {state === 'idle' ? number : state === 'ok' ? '已复制' : '复制失败'}
        </span>
      </span>
      <span className="sr-only" role="status" aria-live="polite">
        {state === 'ok' ? '已复制 QQ 群号' : state === 'fail' ? '复制失败，请手动选择群号' : ''}
      </span>
    </button>
  )
}
