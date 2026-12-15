import { Link, useLocation } from 'react-router-dom'
import { ArrowUp, ArrowUpRight } from 'lucide-react'
import GroupBadge from './GroupBadge'
import { AUDIT_STANDARD, GITHUB, LEAN_PROCESS, SITE } from '../lib/site'
import { useInView } from '../lib/useInView'
import { useData } from '../lib/useData'
import HomeSignature from './HomeSignature'
import BrandMark from './BrandMark'
import type { OpenLibrary } from './Library'
import { useLang, useT } from '../lib/i18n'

export default function Footer({ show, openBulletin }: { show: OpenLibrary; openBulletin: () => void }) {
  const { pathname } = useLocation()
  const lang = useLang()
  const t = useT()
  const brand = <><BrandMark className="desk-mark" />{lang === 'en' ? <span className="pad-wordmark-name">Paper Audit Desk</span> : <>
    <span className="pad-wordmark-name">论文审计台</span><span className="pad-wordmark-sub" aria-hidden="true">PAPER AUDIT DESK</span>
  </>}</>
  const [footer, visible] = useInView<HTMLElement>()
  const { data } = useData(visible ? ['overview'] : [])
  const updated = data.overview?.updated
  return (
    <footer ref={footer} className="journal-footer">
      <div className="wrap">
        <div className="footer-grid">
          <div className="footer-summary">
            {pathname === '/' ? <HomeSignature>{brand}</HomeSignature> : (
              <Link to="/" className="desk-wordmark">{brand}</Link>
            )}
            <p className="pad-tagline">{t('数学形式化验证与学术审阅平台', 'Formal Mathematics Verification & Audit')}</p>
            <p>{t('本站结论只到 L2，仍待人工核实，尚未联系论文作者。',
              'Findings here reach L2 at most: not yet verified by a human, and the authors have not been contacted.')}</p>
            <span>{t('数据更新于', 'Data updated')} <time>{updated ?? '—'}</time></span>
          </div>
          <nav aria-label={t('查阅审计', 'Browse audits')}>
            <h2>{t('查阅审计', 'Browse audits')}</h2>
            <Link to="/dashboard">{t('数据看板', 'Dashboard')}</Link>
            <button type="button" onClick={() => show('all')}>{t('审计池论文', 'Audit pool')}</button>
            <Link to="/results">{t('Lean 命题', 'Lean statements')}</Link>
            <Link to="/findings">{t('问题与证据', 'Findings & evidence')}</Link>
            <button type="button" onClick={() => show('saved')}>{t('我的收藏', 'Saved')}</button>
          </nav>
          <nav aria-label={t('参与和贡献', 'Take part')}>
            <h2>{t('参与和贡献', 'Take part')}</h2>
            <Link to="/join">{t('带 AI 加入', 'Join with AI')}</Link>
            <Link to="/results?section=bounty">{t('赏金榜', 'Bounties')}</Link>
            <Link to="/join?section=recommend">{t('推荐论文', 'Recommended')}</Link>
            <Link to="/community">{t('贡献榜', 'Leaderboard')}</Link>
            <button type="button" data-open-bulletin onClick={openBulletin}>{t('公告栏', 'Bulletin')}</button>
          </nav>
          <nav aria-label={t('项目资源', 'Resources')}>
            <h2>{t('项目资源', 'Resources')}</h2>
            {[[AUDIT_STANDARD, t('审计标准', 'Audit standard')], [LEAN_PROCESS, t('流程说明', 'Process')],
              [SITE + '/join-zh.txt', t('参与说明', 'How to join (Chinese)')], [GITHUB, t('GitHub 仓库', 'GitHub repository')]].map(([url, name]) =>
              <a key={url} href={url} target="_blank" rel="noreferrer">{name} <ArrowUpRight size={13} /></a>
            )}
          </nav>
        </div>
        <div className="footer-base">
          <span>© {new Date().getFullYear()} Paper Audit Desk · Apache-2.0</span>
          <GroupBadge className="footer-group" />
          <button type="button" onClick={() => {
            document.getElementById('main')?.focus({ preventScroll: true })
            window.scrollTo({ top: 0 })
          }}>{t('返回顶部', 'Back to top')} <ArrowUp size={14} /></button>
        </div>
      </div>
    </footer>
  )
}
