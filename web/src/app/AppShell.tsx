import { useEffect, useLayoutEffect, useRef, useState } from 'react'
import { NavLink, Outlet, useLocation } from 'react-router-dom'
import { Moon, Sun, UserRound } from 'lucide-react'
import { useTheme } from '../lib/useTheme'
import { GITHUB, REPO, SITE } from '../lib/site'
import { useData } from '../lib/useData'
import BrandMark from '../components/BrandMark'
import GroupBadge from '../components/GroupBadge'
import ScrollProgress from '../components/ScrollProgress'

function GithubIcon() {
  return (
    <svg viewBox="0 0 16 16" width="16" height="16" fill="currentColor" aria-hidden="true">
      <path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38v-1.33c-2.23.48-2.7-1.07-2.7-1.07-.36-.92-.89-1.17-.89-1.17-.73-.5.06-.49.06-.49.8.06 1.23.83 1.23.83.72 1.22 1.88.87 2.34.66.07-.52.28-.87.51-1.07-1.78-.2-3.65-.89-3.65-3.96 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82a7.6 7.6 0 0 1 4 0c1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.08-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48v2.2c0 .21.15.46.55.38A8 8 0 0 0 16 8c0-4.42-3.58-8-8-8" />
    </svg>
  )
}

const NAV = [
  { to: '/', label: '首页', end: true },
  { to: '/join', label: '加入' },
  { to: '/findings', label: '问题' },
  { to: '/results', label: '论文' },
  { to: '/community', label: '贡献榜' },
]

const TITLES: Record<string, string> = {
  '/': '首页',
  '/join': '加入',
  '/findings': '问题与证据',
  '/results': '论文',
  '/community': '贡献榜',
  '/user': '我的',
}

function Footer() {
  const { data } = useData(['overview'])
  return (
    <footer className="mt-24 border-t border-line">
      <div className="wrap flex flex-col gap-4 py-10 md:flex-row md:items-start md:justify-between">
        <div className="max-w-xl space-y-2 text-sm text-dim">
          <p>
            数据更新于 <span className="num text-ink">{data.overview?.updated ?? '—'}</span> · 尚未联系论文作者 ·{' '}
            <a className="link-quiet" href={`${SITE}/AUDIT_STANDARD.md`}>审计标准</a> · Apache-2.0
          </p>
          <p>交流 QQ 群 832636034 · 本站结论只到 L2，人工核实与联系作者仍在进行。</p>
        </div>
        <div className="flex flex-col gap-2 text-sm text-dim md:text-right">
          <a className="link-quiet" href={GITHUB} target="_blank" rel="noreferrer">github.com/{REPO}</a>
          <a className="link-quiet" href={`${SITE}/join-zh.txt`}>参与说明</a>
          <span className="text-xs">© {new Date().getFullYear()} Paper Audit Desk</span>
        </div>
      </div>
    </footer>
  )
}

export default function AppShell() {
  const { theme, toggle } = useTheme()
  const location = useLocation()

  // 首屏不播 route-enter：初始 pathname 记为已处理，只有之后的路由变化才上动画类。
  // 用 useLayoutEffect 在浏览器绘制前打上 class，避免「先完整显示、再变透明」的闪动。
  const [animateRoute, setAnimateRoute] = useState(false)
  const handledPath = useRef(location.pathname)
  useLayoutEffect(() => {
    if (handledPath.current !== location.pathname) {
      handledPath.current = location.pathname
      setAnimateRoute(true)
    }
  }, [location.pathname])

  useEffect(() => {
    window.scrollTo({ top: 0, behavior: 'auto' })
    const main = document.getElementById('main')
    main?.focus({ preventScroll: true })
    const name = TITLES[location.pathname]
    document.title = name ? name + ' · Paper Audit Desk' : 'Paper Audit Desk · 论文审计台'
    // 窄屏下导航横向滚动：把当前项滚进可视区，否则最后一项会被挡住。
    document
      .querySelector<HTMLElement>('nav[aria-label="主导航"] a[aria-current="page"]')
      ?.scrollIntoView({ block: 'nearest', inline: 'nearest' })
  }, [location.pathname])

  return (
    <div className="flex min-h-dvh flex-col">
      <a
        className="skip-link"
        href="#main"
        onClick={(event) => {
          // HashRouter 会把 #main 当成路由 /main（直接 404）：页内跳转自己来，不动 hash。
          event.preventDefault()
          const main = document.getElementById('main')
          main?.scrollIntoView({ block: 'start' })
          main?.focus({ preventScroll: true })
        }}
      >
        跳到主内容
      </a>
      <header className="relative sticky top-0 z-40 border-b border-line bg-bg">
        <div className="wrap flex flex-wrap items-center gap-x-6 gap-y-2 py-3 max-sm:gap-x-3">
          <NavLink to="/" className="flex min-w-0 items-center gap-2.5" aria-label="Paper Audit Desk 首页">
            <BrandMark className="h-7 w-7 shrink-0" />
            <span className="truncate font-serif text-[17px] font-black tracking-tight max-sm:text-[14px] max-[380px]:hidden">
              Paper Audit Desk
            </span>
          </NavLink>

          <nav className="order-3 flex w-full gap-1 overflow-x-auto lg:order-none lg:w-auto lg:flex-1" aria-label="主导航">
            {NAV.map((item) => (
              <NavLink
                key={item.to}
                to={item.to}
                end={item.end}
                className={({ isActive }) =>
                  'nav-link whitespace-nowrap px-3 py-2 text-sm text-dim' + (isActive ? ' text-ink' : '')
                }
              >
                {item.label}
              </NavLink>
            ))}
          </nav>

          <div className="ml-auto flex shrink-0 items-center gap-2 max-sm:gap-1.5">
            <GroupBadge />
            <NavLink
              to="/user"
              className={({ isActive }) => 'tool-btn' + (isActive ? ' text-ink' : '')}
              aria-label="我的"
              title="我的：个人得分和正在领的论文"
            >
              <UserRound size={16} />
            </NavLink>
            <a className="tool-btn" href={GITHUB} target="_blank" rel="noreferrer" aria-label="GitHub 仓库">
              <GithubIcon />
            </a>
            <button
              type="button"
              onClick={toggle}
              className="tool-btn"
              aria-label={theme === 'dark' ? '切换到亮色' : '切换到深色'}
              aria-pressed={theme === 'dark'}
            >
              <span key={theme} className="theme-icon">
                {theme === 'dark' ? <Sun size={16} /> : <Moon size={16} />}
              </span>
            </button>
          </div>
        </div>
        <ScrollProgress />
      </header>

      <main id="main" tabIndex={-1} className="flex-1 focus:outline-none focus-visible:outline-none">
        <div key={location.pathname} className={animateRoute ? 'route-enter' : undefined}>
          <Outlet />
        </div>
      </main>
      <Footer />
    </div>
  )
}
