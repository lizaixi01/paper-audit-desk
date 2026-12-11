import { cx } from '../lib/cx'
import MathText from './MathText'
import PaperLink from './PaperLink'

export interface LedgerRowProps {
  id: string
  title?: string | null
  cites?: number | null
  tail?: React.ReactNode
  /** 整行作为一个链接（外部地址或站内地址）。 */
  href?: string
  /** 论文标题链接到原文（通常是 arXiv）；与 onClick 同时给时，行仍可点击、标题优先跳转。 */
  titleHref?: string
  onClick?: () => void
  action?: React.ReactNode
  className?: string
}

export default function LedgerRow({ id, title, cites, tail, href, titleHref, onClick, action, className = '' }: LedgerRowProps) {
  const label = title || '（标题待补）'
  const titleCell = titleHref ? (
    <PaperLink id={id} title={title} className="ledger-title block text-sm" titleAttr={label} />
  ) : (
    <span className="ledger-title text-sm" title={label}>
      <MathText text={label} />
    </span>
  )
  const cells = (
    <>
      <span className="num text-xs text-dim">{id}</span>
      {titleCell}
      <span className={cx('ledger-cites num text-right text-xs text-dim tabular', cites == null && 'invisible')}>{cites == null ? '' : '引用 ' + cites}</span>
      <span className="ledger-badge flex flex-wrap items-center gap-2">{tail}</span>
      {action && <span className="justify-self-end">{action}</span>}
    </>
  )
  const cls = cx('ledger', action && 'ledger-has-action', className)

  if (href) {
    return <a className={cls} href={href}>{cells}</a>
  }
  if (onClick) {
    // 标题要跳到 arXiv 时不能把整行做成 <button>（button 里不能再嵌链接）：
    // 行本身保留鼠标点击打开抽屉的便利，键盘用户走行尾的 action 按钮。
    return (
      <div className={cls} onClick={onClick}>
        {cells}
      </div>
    )
  }
  return <div className={cls}>{cells}</div>
}
