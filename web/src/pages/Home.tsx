import { ChartNoAxesCombined } from 'lucide-react'
import { Link, Navigate, useLocation, useOutletContext } from 'react-router-dom'
import { AuditCover, AuditJourney, AuditMethod, AuditPurpose } from '../components/AuditIntroduction'
import ErrorBar from '../components/ErrorBar'
import type { OpenLibrary } from '../components/Library'
import ProgressCount from '../components/ProgressCount'
import { useProgressOverview } from '../lib/useProgressOverview'
import UpdateTime from '../components/UpdateTime'
import { num } from '../lib/format'
import { legacyDashboard } from '../lib/router'
import { problemStages } from '../lib/stats'
import { useData } from '../lib/useData'
import '../styles/home-summary.css'
import { useT } from '../lib/i18n'

export default function Home() {
  const { search, hash } = useLocation()
  const target = legacyDashboard(search, hash)
  if (target) return <Navigate replace to={target} />
  return (
    <div className="overview home-page">
      <AuditCover />
      <div className="wrap">
        <AuditPurpose />
        <AuditMethod />
        <AuditJourney />
        <ProgressSummary />
      </div>
    </div>
  )
}

function ProgressSummary() {
  const showLibrary = useOutletContext<OpenLibrary>()
  const { data, loading, error, retry } = useData(['overview'], ['overview'])
  const { overview, sync } = useProgressOverview(data.overview)
  // 后端算好的阶段数；数据还是旧格式时没有，显示「—」（数据更新中），不自己从别的字段推。
  const published = problemStages(overview)?.published
  const t = useT()
  const value = (count?: number) => overview && count !== undefined ? <ProgressCount target={count} /> : '—'
  return (
    <section id="progress" className="home-summary" tabIndex={-1} aria-labelledby="progress-title" aria-busy={loading}>
      <div className="summary-heading">
        <h2 id="progress-title">{t('审计进展', 'Progress')}</h2>
        <UpdateTime updated={overview?.updated} sync={sync} />
      </div>
      {error ? <ErrorBar onRetry={retry} /> : (
        <div className="summary-figures">
          <button type="button" aria-haspopup="dialog" onClick={() => showLibrary('audited')}>
            <strong>{value(overview?.audited?.length ?? 0)}</strong>
            <span>{t('有命题过审的论文', 'Papers with approved claims')}</span>
          </button>
          <Link to="/results?section=lean">
            <strong>{value(num(overview?.statements))}</strong>
            <span>{t('已审核的 Lean 命题', 'Lean statements reviewed')}</span>
          </Link>
          <Link to="/findings?stage=published">
            <strong title={overview && published === undefined ? t('数据更新中', 'Data updating') : undefined}>{value(published)}</strong>
            <span>{t('已公示问题论文', 'Papers with published findings')}</span>
          </Link>
        </div>
      )}
      <Link to="/dashboard" className="summary-dashboard">
        <ChartNoAxesCombined size={19} aria-hidden="true" />
        {t('查看数据看板', 'Open the dashboard')}
      </Link>
    </section>
  )
}
