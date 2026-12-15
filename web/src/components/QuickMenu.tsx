import { useEffect, useLayoutEffect, useRef, useState, useSyncExternalStore, type ReactNode } from 'react'
import { Link, NavLink, useLocation } from 'react-router-dom'
import { ArrowUpRight, Menu, X } from 'lucide-react'
import { AUDIT_STANDARD, GITHUB, LEAN_PROCESS, SITE } from '../lib/site'
import { useSelectionRail } from '../lib/useSelectionRail'
import { problemStages } from '../lib/stats'
import { useData } from '../lib/useData'
import BrandMark from './BrandMark'
import Avatar from './Avatar'
import { useDefaultUser } from '../lib/useDefaultUser'
import GroupBadge from './GroupBadge'
import type { OpenLibrary } from './Library'
import { useT } from '../lib/i18n'

// 顶栏和手机菜单用同一套名字：同一个入口不能一处叫「看板」、一处叫「数据看板」。
export const NAV = [
  { to: '/', id: 'platform', label: '首页', en: 'Home' },
  { to: '/dashboard', id: 'dashboard', label: '看板', en: 'Dashboard' },
  { to: '/join', id: 'join', label: '加入', en: 'Join' },
  { to: '/findings', id: 'findings', label: '问题', en: 'Findings' },
  { to: '/results', id: 'papers', label: '论文', en: 'Papers' },
  { to: '/community', id: 'community', label: '贡献榜', en: 'Leaderboard' },
] as const

type Section = typeof NAV[number]
type Props = { show: OpenLibrary }
// 半屏窗口（约 700–900px）仍放得下六个链接，只有手机宽度才收进菜单。
const narrow = window.matchMedia('(max-width: 640px)')
function subscribe(notify: () => void) {
  narrow.addEventListener('change', notify)
  return () => narrow.removeEventListener('change', notify)
}

// Both layouts use the same destinations, counters and active state.
function MenuLinks({ section, active, show, close }: Props & { section: Section; active: boolean; close: () => void }) {
  const { data } = useData(active && section.id === 'findings' ? ['overview'] : [])
  const stages = problemStages(data.overview)
  const { pathname, search, hash } = useLocation()
  const t = useT()

  function page(to: string, label: ReactNode, anchor?: string, count?: number) {
    const here = to === pathname + search + hash
    return (
      <Link to={to} state={anchor ? { menuAnchor: anchor } : null} aria-current={here ? 'page' : undefined} onClick={event => {
        if (event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return
        close()
        if (here) {
          event.preventDefault()
          const target = anchor && document.getElementById(anchor)
          if (target) target.scrollIntoView({ block: 'start' })
          else window.scrollTo({ top: 0 })
        } else if (to === pathname || (pathname === '/results' && to.startsWith('/results?'))) {
          window.scrollTo({ top: 0 })
        }
      }}>{label}{count != null && <span className="menu-count">{count}</span>}</Link>
    )
  }
  function external(href: string, label: string) {
    return <a href={href} target="_blank" rel="noreferrer" onClick={close}>{label} <ArrowUpRight /></a>
  }
  function library(scope: 'all' | 'open' | 'saved', label: string) {
    return <button type="button" className={scope === 'saved' ? 'saved-trigger' : undefined}
      aria-haspopup="dialog" onClick={() => { close(); show(scope) }}>{label}</button>
  }

  switch (section.id) {
    case 'platform': return (
      <>
        <div>
          <h3>{t('了解平台', 'About')}</h3>
          {page('/', t('首页', 'Home'))}
          {external(LEAN_PROCESS, t('审计流程', 'Audit process'))}
          {external(AUDIT_STANDARD, t('审计标准', 'Audit standard'))}
        </div>
        <div>
          <h3>{t('项目资源', 'Resources')}</h3>
          {external(GITHUB, t('GitHub 仓库', 'GitHub repository'))}
          {external(SITE + '/join-zh.txt', t('参与说明', 'How to join (Chinese)'))}
        </div>
      </>
    )
    case 'dashboard': return (
      <div>
        {page('/dashboard', t('审计概览', 'Overview'), 'overview')}
        {page('/dashboard?section=pool', t('论文分布', 'Paper pool'), 'pool')}
        {page('/dashboard?section=directions', t('方向进度', 'By direction'), 'directions')}
        {page('/dashboard?section=trend', t('提交趋势', 'Submission trend'), 'trend')}
        {page('/dashboard?section=desk-ai', t('AI 待办', 'AI queue'), 'desk-ai')}
      </div>
    )
    case 'join': return (
      <div>
        {page('/join', t('加入指南', 'Getting started'))}
        {library('open', t('可领取论文', 'Open papers'))}
        {page('/join?section=recommend', t('推荐论文', 'Recommended'), 'recommend')}
      </div>
    )
    case 'findings': return (
      <div>
        {page('/findings', t('全部问题', 'All findings'), undefined, stages?.total)}
        {page('/findings?stage=published', t('已公示', 'Published'), 'lean-confirmed-title', stages?.published)}
        {page('/findings?stage=reviewing', t('复核中', 'Under review'), 'reviewing', stages?.pending)}
        {page('/findings?stage=misprints', t('只有笔误或轻微问题', 'Typos and minor issues only'), 'misprints')}
      </div>
    )
    case 'papers': return (
      <>
        <div>
          <h3>{t('查阅论文', 'Browse papers')}</h3>
          {page('/results?section=bounty', t('赏金榜', 'Bounties'), 'bounty')}
          {page('/results?section=lean', t('已提交的论文', 'Submitted papers'), 'lean')}
          {library('all', t('审计池论文', 'Audit pool'))}
          {library('saved', t('我的收藏', 'Saved'))}
        </div>
        <div>
          <h3>{t('Lean 命题', 'Lean statements')}</h3>
          {page('/results?filter=proved', t('已证明', 'Proved'))}
          {page('/results?filter=frozen', t('待证明', 'Awaiting proof'))}
          {page('/results?filter=done', t('问题已公示', 'Finding published'))}
        </div>
      </>
    )
    case 'community': return (
      <div>
        {page('/community', t('贡献榜', 'Leaderboard'))}
        {page('/community#pioneers', t('审计先驱者', 'Pioneers'), 'pioneers')}
        <GroupBadge />
      </div>
    )
  }
}

// 顶栏只放六个直达链接：不挂下拉，子页面在各页内部导航。
function DesktopNav() {
  const { pathname } = useLocation()
  const rail = useSelectionRail(pathname)
  const t = useT()
  return (
    <nav className="desk-nav" ref={rail} aria-label={t('主导航', 'Main')}>
      {NAV.map(item => (
        <div key={item.id} className="nav-slot" data-rail-current={pathname === item.to ? '' : undefined}>
          <NavLink to={item.to} end className="nav-link" onClick={() => {
            if (pathname === item.to) window.scrollTo({ top: 0 })
          }}>{t(item.label, item.en)}</NavLink>
        </div>
      ))}
    </nav>
  )
}

function MenuGroup({ id, label, selected, toggle, children }: {
  id: string; label: string; selected: string; toggle: (id: string) => void; children: ReactNode
}) {
  const open = selected === id
  return (
    <div className="menu-group">
      <button type="button" id={'menu-' + id} className="menu-row"
        aria-expanded={open} aria-controls={'menu-items-' + id} onClick={() => toggle(open ? '' : id)}>
        {label}<span className="menu-plus" aria-hidden="true" />
      </button>
      <div className="menu-fold" id={'menu-items-' + id} inert={!open}>
        <div><div className="menu-links">{children}</div></div>
      </div>
    </div>
  )
}

function MobileNav(props: Props) {
  const me = useDefaultUser()
  const location = useLocation()
  const drawer = useRef<HTMLDialogElement>(null)
  const list = useRef<HTMLElement>(null)
  const [selected, toggle] = useState('')
  const t = useT()
  const close = () => drawer.current?.close()
  useEffect(() => { close() }, [location.key])

  // The logo and actions stay put. Follow only the expanding group, even when
  // a taller group above it is closing or a landscape phone has little room.
  useLayoutEffect(() => {
    const nav = list.current
    const active = nav?.querySelector<HTMLElement>('[aria-expanded=true]')?.parentElement
    if (!nav || !active) return
    const observer = new ResizeObserver(() => {
      const frame = nav.getBoundingClientRect()
      const row = active.getBoundingClientRect()
      const offset = Math.min(row.top - frame.top, Math.max(0, row.bottom - frame.bottom))
      if (Math.abs(offset) >= 1) nav.scrollTop += offset
    })
    observer.observe(active)
    return () => observer.disconnect()
  }, [selected])

  function openMenu() {
    toggle('')
    drawer.current?.showModal()
    if (list.current) list.current.scrollTop = 0
  }

  function home(to: string) {
    close()
    if (location.pathname === to) window.scrollTo({ top: 0 })
  }

  return (
    <>
      <button title={t('快捷菜单', 'Menu')} className="tool-btn menu-trigger" type="button" onClick={openMenu}
        aria-label={t('打开快捷菜单', 'Open menu')} aria-haspopup="dialog" aria-controls="desk-menu"><Menu size={21} /></button>
      <dialog className="quick-menu" id="desk-menu" aria-label={t('快捷菜单', 'Menu')} ref={drawer}>
        <div className="menu-sheet">
          <div className="menu-heading">
            <Link to="/" onClick={() => home('/')}><BrandMark /><span className="pad-wordmark-name">{t('论文审计台', 'Paper Audit Desk')}</span></Link>
            <button type="button" aria-label={t('关闭快捷菜单', 'Close menu')} onClick={close}><X size={22} strokeWidth={1.55} /></button>
          </div>
          <nav className="menu-index" aria-label={t('主导航', 'Main')} ref={list}>
            {NAV.map(item => (
              <MenuGroup key={item.id} selected={selected} toggle={toggle} id={item.id} label={t(item.label, item.en)}>
                <MenuLinks {...props} section={item} active={selected === item.id} close={close} />
              </MenuGroup>
            ))}
            <NavLink to="/user" onClick={() => home('/user')}>
              {t('我的审计', 'My audits')}{me && <Avatar user={me} size={30} />}
            </NavLink>
          </nav>
          <div className="menu-actions">
            <button type="button" aria-haspopup="dialog" onClick={() => { close(); props.show('all') }}>{t('查找论文', 'Find papers')}</button>
            <Link to="/join" onClick={() => home('/join')}>{t('带 AI 加入', 'Join with AI')}</Link>
          </div>
        </div>
      </dialog>
    </>
  )
}

export default function QuickMenu(props: Props) {
  const mobile = useSyncExternalStore(subscribe, () => narrow.matches)
  return mobile ? <MobileNav {...props} /> : <DesktopNav />
}
