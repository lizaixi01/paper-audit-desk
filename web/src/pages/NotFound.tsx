import { useEffect } from 'react'
import { Link, useLocation, useNavigate } from 'react-router-dom'

/**
 * 旧静态站的页内锚点（QQ 群、issue 里流通过的地址，如 index.html#bounty）。
 * HashRouter 把 #bounty 当成路由 /bounty，这里落到对应的新位置，不让老链接 404。
 */
const LEGACY_ANCHORS: Record<string, string> = {
  bounty: '/join?section=bounty',
  dirs: '/join',
  hunt: '/join',
  branches: '/join',
  steps: '/join',
  tasks: '/join',
  found: '/findings',
}

export default function NotFound() {
  const { pathname } = useLocation()
  const navigate = useNavigate()
  const legacy = LEGACY_ANCHORS[pathname.replace(/^\//, '')]

  useEffect(() => {
    if (legacy) navigate(legacy, { replace: true })
  }, [legacy, navigate])

  if (legacy) return null

  return (
    <div className="wrap flex min-h-[61.8vh] flex-col items-start justify-center py-[89px]">
      <h1 className="display text-4xl">这条记录不在档案里。</h1>
      <p className="mt-[21px] text-sm text-dim">地址可能写错了，或者这条结论已经被撤回。</p>
      <div className="mt-[34px] flex gap-[13px]">
        <Link className="border border-vermilion bg-vermilion px-4 py-2 text-sm text-[color:var(--on-vermilion)]" to="/">回概览</Link>
        <Link className="border border-line px-4 py-2 text-sm" to="/findings">看问题与证据</Link>
      </div>
    </div>
  )
}
