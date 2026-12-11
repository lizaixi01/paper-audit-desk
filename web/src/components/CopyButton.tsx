import { useCallback, useRef, useState } from 'react'
import { Check, Copy } from 'lucide-react'
import { cx } from '../lib/cx'

function legacyCopy(text: string): boolean {
  try {
    const t = document.createElement('textarea')
    t.value = text
    t.setAttribute('readonly', '')
    t.style.cssText = 'position:fixed;top:0;left:0;opacity:0'
    document.body.appendChild(t)
    t.select()
    t.setSelectionRange(0, text.length)
    const ok = document.execCommand('copy')
    t.remove()
    return ok
  } catch {
    return false
  }
}

/** 写剪贴板；无 https/权限时退回 execCommand，返回是否成功。 */
export async function copyText(text: string): Promise<boolean> {
  try {
    await navigator.clipboard.writeText(text)
    return true
  } catch {
    return legacyCopy(text)
  }
}

export default function CopyButton({
  text,
  label,
  compact = false,
  className = '',
  primary = false,
  ariaLabel,
}: {
  text: string
  label: string
  compact?: boolean
  className?: string
  primary?: boolean
  ariaLabel?: string
}) {
  const [state, setState] = useState<'idle' | 'ok' | 'fail'>('idle')
  const timer = useRef<ReturnType<typeof setTimeout> | null>(null)

  const flash = useCallback((s: 'ok' | 'fail') => {
    setState(s)
    if (timer.current) clearTimeout(timer.current)
    timer.current = setTimeout(() => setState('idle'), 1800)
  }, [])

  const copy = useCallback(async () => {
    flash((await copyText(text)) ? 'ok' : 'fail')
  }, [text, flash])

  return (
    <button
      type="button"
      onClick={copy}
      aria-label={ariaLabel}
      className={cx(
        'inline-flex items-center justify-center gap-2 border transition-colors',
        primary
          ? 'border-vermilion bg-vermilion px-4 py-2.5 text-sm font-semibold text-[color:var(--on-vermilion)] hover:bg-vermilion/90'
          : compact
            ? 'border-line px-2.5 py-1.5 text-xs text-dim hover:text-ink'
            : 'border-line bg-surface px-3.5 py-2 text-sm hover:border-dim',
        className,
      )}
    >
      {state === 'ok' ? <Check size={14} /> : <Copy size={14} />}
      <span>{state === 'ok' ? '已复制' : state === 'fail' ? '复制失败' : label}</span>
      <span className="sr-only" role="status" aria-live="polite">{state === 'ok' ? '已复制' : state === 'fail' ? '复制失败，请手动选择文本' : ''}</span>
    </button>
  )
}
