import type { MouseEvent } from 'react'
import { cx } from '../lib/cx'

export const PREPRINT_HINT = 'OpenAlex、Semantic Scholar、arXiv 都没查到这篇的期刊或会议版本。可能只是预印本，也可能是这几个库没收录或没对上，不代表论文没发表。'

export interface PubInfo {
  preprint?: unknown
  venue?: unknown
  doi?: unknown
}

const BOX = 'ml-2 inline-block max-w-[22rem] truncate whitespace-nowrap border px-1.5 align-middle font-sans text-[11px] font-normal leading-4'

/**
 * 发表情况小标记，只读后端 tools/venue.py 算好的字段：
 * preprint === true →「未查到发表版本」；preprint === false →「已发表 · 发表处」，有 DOI 就链到正式版本。没查过（字段缺失）不标。
 * 不用 status-tag，免得和状态标签混在一起。
 */
export default function PubMark({ info, className = '' }: { info?: PubInfo | null; className?: string }) {
  if (!info) return null
  if (info.preprint === true) {
    return <span title={PREPRINT_HINT} className={cx('preprint-mark border-dashed border-line text-dim', BOX, className)}>未查到发表版本</span>
  }
  if (info.preprint !== false) return null
  const venue = typeof info.venue === 'string' ? info.venue.trim() : ''
  const doi = typeof info.doi === 'string' ? info.doi.trim() : ''
  const label = venue ? '已发表 · ' + venue : '已发表'
  const hint = (venue ? '发表于 ' + venue : '查到了正式发表版本') + (doi ? '（DOI ' + doi + '，点击打开）' : '')
  const cls = cx('published-mark border-mineral/50 text-mineral', BOX, className)
  if (!doi) return <span title={hint} className={cls}>{label}</span>
  // 放在 <summary> 里时，点链接不要顺带展开/收起
  const stop = (event: MouseEvent) => event.stopPropagation()
  return (
    <a href={'https://doi.org/' + doi} target="_blank" rel="noreferrer" onClick={stop} title={hint} className={cx(cls, 'hover:underline')}>
      {label} ↗
    </a>
  )
}
