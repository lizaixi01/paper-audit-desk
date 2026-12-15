import type { MouseEvent } from 'react'
import MathText from './MathText'
import { cx } from '../lib/cx'
import { paperSource, paperUrl } from '../lib/site'

/**
 * 论文标题链接：点击在原文（arXiv，或 DOI 论文的出版方页面，新标签页）打开。
 * 标题里可能有 $…$ 公式，所以统一交给 MathText；点击一律 stopPropagation，
 * 避免在 <summary> / 可点击行里同时触发展开或抽屉。
 * marker：标题后跟一个很小的 ↗，给「可跳转」一点可见提示（不在密集账本行里用）。
 */
export default function PaperLink({
  id,
  title,
  className = '',
  marker = false,
  titleAttr,
}: {
  id: string
  title?: string | null
  className?: string
  marker?: boolean
  titleAttr?: string
}) {
  const label = (title || '').trim() || '（标题待补）'
  const onClick = (event: MouseEvent) => event.stopPropagation()
  return (
    <a
      href={paperUrl(id)}
      target="_blank"
      rel="noreferrer"
      onClick={onClick}
      title={titleAttr || '在 ' + paperSource(id) + ' 打开 ' + id}
      aria-label={label + '（在 ' + paperSource(id) + ' 打开，新标签页）'}
      className={cx('paper-link min-w-0 hover:underline', className)}
    >
      {/* 标题一律按行内排：$$…$$ 若按块级渲染，会把行基线撑开、把 ↗ 挤到下一行。 */}
      <MathText text={label} inline />
      {marker && (
        <span aria-hidden="true" className="ml-0.5 align-super text-[11px] font-normal leading-none text-dim">
          ↗
        </span>
      )}
    </a>
  )
}
