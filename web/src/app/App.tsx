import { HashRouter, Navigate, Route, Routes, useLocation } from 'react-router-dom'
import AppShell from './AppShell'
import Overview from '../pages/Overview'
import Join from '../pages/Join'
import Findings from '../pages/Findings'
import Results from '../pages/Results'
import Community from '../pages/Community'
import User from '../pages/User'
import NotFound from '../pages/NotFound'

export default function App() {
  return (
    <HashRouter>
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
    </HashRouter>
  )
}

/** 旧地址（#/lean）并进了「论文」页：跳过去，查询参数原样带上。 */
function KeepQuery({ to }: { to: string }) {
  const { search } = useLocation()
  return <Navigate to={to + search} replace />
}
