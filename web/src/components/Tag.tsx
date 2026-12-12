import type { Tag as TagType } from '../lib/desk'
import { cx } from '../lib/cx'

const TONE: Record<string, string> = {
  vermilion: 'border-vermilion/70 text-vermilion',
  amber: 'border-amber/70 text-amber',
  mineral: 'border-mineral/60 text-mineral',
  neutral: 'border-line text-dim',
  /** 实心朱红：知名作者或里程碑论文的醒目标签。 */
  spot: 'border-vermilion bg-vermilion font-semibold text-[color:var(--on-vermilion)]',
}

export default function Tag({ tag, className = '' }: { tag: TagType; className?: string }) {
  return (
    <span className={cx('inline-flex items-center border px-2 py-0.5 font-mono text-[11px] leading-tight tracking-wide', TONE[tag.tone], className)}>
      {tag.label}
    </span>
  )
}
