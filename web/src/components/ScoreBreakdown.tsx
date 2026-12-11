import { useId } from 'react'
import type { Composition } from '../lib/score'
import { shownTotal } from '../lib/score'
import type { LeaderboardEntry } from '../lib/types'
import { fmtInt, num } from '../lib/format'
import { cx } from '../lib/cx'

/**
 * 贡献榜行内的分数组成。12px 辅助文字，逐项标出「动作 件数 单位 · 分数 分」。
 * Python 时期与早期内部流水线（early_points）各单独一行灰字，明说只作荣誉记录、不计分。
 * 测试钩子：容器 [data-score-breakdown]，每部分 [data-kind][data-points]，
 * 总分 [data-score-total]（纯数字，视觉上由右侧总分承担，这里给读屏与冒烟测试）。
 * 降级折算时 parts 仅供参考，[data-score-total] 仍等于榜单总分。
 */
export default function ScoreBreakdown({
  entry,
  composition,
  className = '',
}: {
  entry: LeaderboardEntry
  composition?: Composition
  className?: string
}) {
  const points = num(entry.points)
  const comp = composition ?? { parts: [], total: points, estimated: false }
  const { parts, estimated } = comp
  const total = shownTotal(comp, entry.points)
  const reviewed = num(entry.reviewed)
  const early = num(entry.early_points)
  const noteId = useId()

  return (
    <div data-score-breakdown aria-describedby={estimated ? noteId : undefined} className={cx('mt-1.5', className)}>
      <p className="flex flex-wrap items-baseline gap-x-3 gap-y-1 text-xs leading-6 text-dim">
        {estimated && (
          <span
            className="border border-line bg-surface-2 px-1.5 text-[11px] leading-5 text-dim"
            title="Lean 计分明细缺失，按件数 × 基础分值折算，仅供参考"
          >
            按件折算
          </span>
        )}
        {parts.length ? (
          parts.map((p) => (
            <span key={p.kind} data-kind={p.kind} data-points={p.points} className="whitespace-nowrap">
              {p.label} <span className="num">{fmtInt(p.count)}</span> {p.unit}
              <span aria-hidden="true" className="mx-1 text-line">·</span>
              <span className="num font-medium text-ink">{fmtInt(p.points)}</span> 分
            </span>
          ))
        ) : (
          <span>暂无得分构成</span>
        )}
        <span className="sr-only">
          合计<span data-score-total>{total}</span>分{estimated ? '，按件折算，仅供参考' : ''}
        </span>
        {estimated && (
          <span id={noteId} className="sr-only">
            按件折算，仅供参考
          </span>
        )}
      </p>
      {reviewed > 0 && (
        <p className="mt-0.5 text-xs leading-6 text-dim">
          Python 时期审计 <span className="num">{fmtInt(reviewed)}</span> 篇 · 荣誉记录，不计分
        </p>
      )}
      {early > 0 && (
        <p className="mt-0.5 text-xs leading-6 text-dim">
          早期贡献：<span className="num">{fmtInt(early)}</span> 分，荣誉记录，不计分；要拿分请按现在的流程重新提交
        </p>
      )}
    </div>
  )
}
