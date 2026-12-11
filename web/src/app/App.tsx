import { HashRouter, Route, Routes } from 'react-router-dom'
import AppShell from './AppShell'
import Overview from '../pages/Overview'
import Join from '../pages/Join'
import Recommend from '../pages/Recommend'
import Findings from '../pages/Findings'
import Lean from '../pages/Lean'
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
          <Route path="recommend" element={<Recommend />} />
          <Route path="findings" element={<Findings />} />
          <Route path="lean" element={<Lean />} />
          <Route path="results" element={<Results />} />
          <Route path="community" element={<Community />} />
          <Route path="user" element={<User />} />
          <Route path="*" element={<NotFound />} />
        </Route>
      </Routes>
    </HashRouter>
  )
}
