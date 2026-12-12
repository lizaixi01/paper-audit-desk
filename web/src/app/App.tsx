import { BrowserRouter, Navigate, Route, Routes, useLocation } from 'react-router-dom'
import AppShell from './AppShell'
import Overview from '../pages/Overview'
import Join from '../pages/Join'
import Findings from '../pages/Findings'
import Results from '../pages/Results'
import Community from '../pages/Community'
import User from '../pages/User'
import NotFound from '../pages/NotFound'
import { routerBasename } from '../lib/router'

// 同一份构建产物有两种挂法：GitHub Pages 项目站挂在 /paper-audit-desk/ 下，
// Cloudflare Pages 镜像挂在站点根（地址栏是 /join、/user）。basename 按当前地址自适应。
// 地址栏里不再出现 HashRouter 的 #/；旧的 #/… 与 .html 地址由 index.html 里的迁移脚本改写。
const BASENAME = routerBasename(window.location.pathname)

export default function App() {
  return (
    <BrowserRouter basename={BASENAME}>
      <Routes>
        <Route element={<AppShell />}>
          <Route index element={<Overview />} />
          <Route path="join" element={<Join />} />
          <Route path="recommend" element={<Navigate to="/join?section=recommend" replace />} />
          <Route path="findings" element={<Findings />} />
          <Route path="lean" element={<KeepQuery to="/results" />} />
          <Route path="results" element={<Results />} />
          <Route path="community" element={<Community />} />
          <Route path="user" element={<User />} />
          <Route path="*" element={<NotFound />} />
        </Route>
      </Routes>
    </BrowserRouter>
  )
}

/** 旧地址（#/lean）并进了「论文」页：跳过去，查询参数原样带上。 */
function KeepQuery({ to }: { to: string }) {
  const { search } = useLocation()
  return <Navigate to={to + search} replace />
}
