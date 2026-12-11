import { useMemo } from 'react'
import katex from 'katex'

const cache = new Map<string, React.ReactNode[]>()
const LIMIT = 800

/**
 * inline：把 $$…$$ 也按行内公式排（标题、账本行等行内上下文用）。
 * 默认按块级公式排，供报告正文使用。
 */
function render(text: string, inline: boolean): React.ReactNode[] {
  const out: React.ReactNode[] = []
  const re = /(\$\$[\s\S]+?\$\$|\$[^$\n]+?\$)/g
  let last = 0
  let m: RegExpExecArray | null
  let key = 0
  while ((m = re.exec(text))) {
    if (m.index > last) out.push(text.slice(last, m.index))
    const raw = m[0]
    const dollar = raw.startsWith('$$')
    const display = dollar && !inline
    const tex = raw.slice(dollar ? 2 : 1, dollar ? -2 : -1)
    try {
      out.push(
        <span
          key={'m' + key++}
          className={display ? 'block overflow-x-auto py-1' : 'inline'}
          dangerouslySetInnerHTML={{ __html: katex.renderToString(tex, { displayMode: display, throwOnError: false, strict: 'ignore' }) }}
        />,
      )
    } catch {
      out.push(raw)
    }
    last = m.index + raw.length
  }
  if (last < text.length) out.push(text.slice(last))
  return out
}

export default function MathText({
  text,
  className,
  inline = false,
}: {
  text?: string | null
  className?: string
  inline?: boolean
}) {
  const value = text ?? ''
  const nodes = useMemo(() => {
    if (!value) return []
    const key = (inline ? 'i:' : 'b:') + value
    const hit = cache.get(key)
    if (hit) return hit
    const rendered = render(value, inline)
    if (cache.size > LIMIT) cache.delete(cache.keys().next().value as string)
    cache.set(key, rendered)
    return rendered
  }, [value, inline])
  return <span className={className}>{nodes}</span>
}
