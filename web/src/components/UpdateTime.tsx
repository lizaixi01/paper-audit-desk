import { useContext } from 'react'
import { PageContext } from '../lib/pageData'
import { History, RefreshCw } from 'lucide-react'
import { live, refresh, usePublicationStatus } from '../lib/live'
import { useT } from '../lib/i18n'

export default function UpdateTime({ updated, sync }: {
  updated?: string
  sync?: { status: 'idle' | 'checking' | 'stale'; check: () => Promise<void> }
}) {
  const publication = usePublicationStatus()
  const view = useContext(PageContext)
  sync ??= view ?? undefined
  const t = useT()
  const status = sync?.status ?? publication
  if (!updated) return null
  if (!live && !sync) return <span className="snapshot-time"><History size={15} />{t('更新于（北京时间）', 'Updated (UTC+8)')} {updated}</span>

  const stale = status === 'stale'
  const title = stale ? t('暂时无法同步，保留上次数据。点击重试', 'Sync failed; showing the last data. Click to retry') : view
    ? t('每 30 秒检查一次，点击立即更新', 'Checks every 30 seconds. Click to check now')
    : sync
    ? t('页面可见时每 15 秒检查审计进展。点击立即检查', 'Checks for progress every 15 s while visible. Click to check now')
    : t('页面打开时每分钟检查 GitHub 更新。点击立即检查', 'Checks GitHub every minute while open. Click to check now')
  return (
    <button type="button" className="snapshot-time publication-time" title={title}
      aria-label={title + t('，数据更新于 ', '. Data updated ') + updated} aria-busy={status === 'checking'}
      onClick={() => void (sync ? sync.check() : refresh())}>
      <RefreshCw size={15} aria-hidden="true" />
      {stale ? t('同步失败 · ', 'Sync failed · ') : t('更新于（北京时间）', 'Updated (UTC+8) ')}{updated}
    </button>
  )
}
