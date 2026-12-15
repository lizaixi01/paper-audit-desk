import { useEffect, useMemo, useRef, useState } from 'react'
import { Link } from 'react-router-dom'
import { ArrowRight, Crown, Megaphone, X } from 'lucide-react'
import Avatar from './Avatar'
import MathText from './MathText'
import Tag from './Tag'
import { useData } from '../lib/useData'
import { snapshot } from '../lib/content'
import { fmtInt } from '../lib/format'
import { burst } from '../lib/burst'
import { userPath } from '../lib/site'
import {
  bulletinDue, bulletinMuted, hunters, markBulletinSeen, problemRows, setBulletinMuted, weeklyTop,
  type ProblemRow,
} from '../lib/bulletin'
import type { Tag as TagType } from '../lib/desk'
import '../styles/bulletin.css'

const NAMES = ['lean_credits', 'tasks', 'activity', 'overview', 'findings'] as const
const PROBLEM_LIMIT = 4

/** 和问题页的叫法一致：已公示的是 Lean 确认（L2）；早期结果（AI4math）保留来源标签。 */
const STAGE_TAG: Record<Exclude<ProblemRow['stage'], 'pending'>, TagType> = {
  published: { label: 'Lean 确认', tone: 'vermilion' },
  early: { label: '早期结果', tone: 'neutral' },
}

/** 烟花在面板落地的那一刻放（和 bulletin.css 的 --impact 对齐）。 */
const IMPACT_MS = 290
const FX_COLORS = ['--vermilion', '--amber', '--mineral', '--signal']

const local = (): Storage | undefined => { try { return window.localStorage } catch { return undefined } }
const session = (): Storage | undefined => { try { return window.sessionStorage } catch { return undefined } }
const md = (date: string): string => date.slice(5)

function Who({ user, close }: { user: string; close: () => void }) {
  return <Link to={userPath(user)} onClick={close} className="bulletin-who">@{user}</Link>
}

/**
 * 公告栏弹窗：进站自动弹一次（每次访问一次；勾了「不再提醒」就不再自动弹），
 * 页脚的「公告栏」可以随时再打开（forced）。
 * 数据只在要弹的时候才请求；三块都没内容时不自动弹。
 */
export default function Bulletin({ forced, onClosed }: { forced: boolean; onClosed: () => void }) {
  const dialogRef = useRef<HTMLDialogElement | null>(null)
  const canvasRef = useRef<HTMLCanvasElement | null>(null)
  // 导出的单文件快照不弹：那是给人离线翻的存档。
  const [due, setDue] = useState(() => !snapshot && bulletinDue(local(), session()))
  const [open, setOpen] = useState(false)
  const [mute, setMute] = useState(false)
  // 只有用户自己动过复选框才写回存储：别的标签页勾的「不再提醒」不能被这里一次普通关闭抹掉。
  const touched = useRef(false)
  const want = due || forced || open
  const { data, loading, error } = useData(want ? NAMES : [], want ? NAMES : [])

  const view = useMemo(() => {
    const problems = problemRows(data.overview, data.findings, data.lean_credits, data.tasks)
    return {
      hunters: hunters(data.lean_credits, data.tasks),
      week: weeklyTop(data.activity),
      // 还在等审计台 AI 定性的不能叫「实质性」：这里只列已公示的（和 problemStages().published 同一批），其余只报篇数。
      // overview 没取到时篇数会少算（只剩早期结果），这一块整个不显示。
      problems: data.overview ? problems.filter((p) => p.stage !== 'pending') : [],
      early: problems.filter((p) => p.stage === 'early').length,
      pending: problems.filter((p) => p.stage === 'pending').length,
    }
  }, [data.lean_credits, data.tasks, data.activity, data.overview, data.findings])
  const empty = !view.hunters.length && !view.week && !view.problems.length
  // useData 刚换上这组文件名的那一帧 loading 还是 false：要么五份都到了，要么确实有取不到的，才算有结果。
  const ready = want && !loading && (error || NAMES.every((n) => data[n] != null))

  useEffect(() => {
    if (open || !ready) return
    touched.current = false
    if (forced) {
      // 数据还没到就点了页脚：这也算这次访问弹过了，关掉后不再自动弹一遍。
      if (due) markBulletinSeen(session())
      setDue(false)
      setMute(bulletinMuted(local()))
      setOpen(true)
      return
    }
    if (!due) return
    setDue(false)
    // 有数据没取到、或深链直接打开了抽屉时不自动弹；这次不算弹过，下次进站再弹。
    if (error || empty || document.querySelector('dialog[open]')) return
    markBulletinSeen(session())
    setMute(false)
    setOpen(true)
  }, [open, ready, forced, due, empty, error])

  useEffect(() => {
    const el = dialogRef.current
    if (!open || !el || el.open) return
    el.showModal()
    el.querySelector<HTMLElement>('.bulletin-ok')?.focus({ preventScroll: true })
  }, [open])

  // 炸开：落地时放烟花、整页震一下。只是装饰，开了「减少动效」就都不做。
  useEffect(() => {
    const canvas = canvasRef.current
    if (!open || !canvas || window.matchMedia('(prefers-reduced-motion: reduce)').matches) return
    const root = document.documentElement
    const style = getComputedStyle(root)
    const colors = [...FX_COLORS.map((name) => style.getPropertyValue(name).trim()).filter(Boolean), '#ffffff', '#ffd54a']
    let stop = () => {}
    root.classList.add('bulletin-quake')
    const fire = window.setTimeout(() => { stop = burst(canvas, colors) }, IMPACT_MS)
    const calm = window.setTimeout(() => root.classList.remove('bulletin-quake'), 1000)
    return () => {
      window.clearTimeout(fire)
      window.clearTimeout(calm)
      root.classList.remove('bulletin-quake')
      stop()
    }
  }, [open])

  const close = () => dialogRef.current?.close()
  const handleClosed = () => {
    if (touched.current) setBulletinMuted(mute, local())
    setOpen(false)
    onClosed()
  }

  if (!open) return null
  const { week } = view
  const more = view.problems.length - PROBLEM_LIMIT
  return (
    <dialog
      ref={dialogRef}
      className="bulletin"
      aria-labelledby="bulletin-title"
      onClose={handleClosed}
      onClick={(event) => { if (event.target === dialogRef.current) close() }}
    >
      <div className="bulletin-fx" aria-hidden="true">
        <i className="bulletin-rays" />
        <i className="bulletin-flash" />
        <i className="bulletin-ring" /><i className="bulletin-ring" /><i className="bulletin-ring" />
      </div>
      <div className="bulletin-frame">
      <div className="bulletin-panel">
        <header className="bulletin-head">
          <span className="bulletin-stamp"><Megaphone size={15} aria-hidden="true" />号外</span>
          <h2 id="bulletin-title">审计台公告栏</h2>
          <button type="button" className="bulletin-x" onClick={close} aria-label="关闭公告栏"><X size={18} /></button>
        </header>

        <div className="bulletin-body scroll-thin">
          {empty && <p className="bulletin-note">暂时没有新公告。</p>}

          {view.hunters.length > 0 && (
            <section data-bulletin="hunters" aria-labelledby="bulletin-hunters">
              <h3 id="bulletin-hunters">赏金猎人</h3>
              <p className="bulletin-note">在知名作者、里程碑论文上拿到分的人，按分数排。</p>
              <ol className="bulletin-list">
                {view.hunters.map((h) => (
                  <li key={h.user + h.paper} className="bulletin-row">
                    <Avatar user={h.user} size={30} />
                    <div className="bulletin-main">
                      <div className="bulletin-line">
                        <Who user={h.user} close={close} />
                        <Tag tag={{ label: h.spotlight, tone: 'spot' }} className="bulletin-tag" />
                      </div>
                      <Link to={'/results?paper=' + encodeURIComponent(h.paper)} onClick={close} className="bulletin-paper">
                        <MathText text={h.title || h.paper} inline />
                      </Link>
                      <span className="bulletin-sub">
                        {h.kinds.join(' · ')}{h.citations > 0 && <> · 引用 {fmtInt(h.citations)}</>}
                      </span>
                    </div>
                    <span className="bulletin-score num">+{fmtInt(h.points)}<small>分</small></span>
                  </li>
                ))}
              </ol>
            </section>
          )}

          {week && (
            <section data-bulletin="week" aria-labelledby="bulletin-week">
              <h3 id="bulletin-week">{week.label}得分王</h3>
              <p className="bulletin-note">
                {md(week.from)} 至 {md(week.to)}，北京时间，周一起算。
              </p>
              <ol className="bulletin-podium">
                {week.rows.map((r, i) => (
                  <li key={r.user} data-rank={i + 1}>
                    <span className="bulletin-rank num">{i === 0 ? <Crown size={16} aria-label="第 1 名" /> : i + 1}</span>
                    <Avatar user={r.user} size={i === 0 ? 34 : 26} />
                    <Who user={r.user} close={close} />
                    <span className="bulletin-score num">{fmtInt(r.points)}<small>分</small></span>
                  </li>
                ))}
              </ol>
            </section>
          )}

          {view.problems.length > 0 && (
            <section data-bulletin="problems" aria-labelledby="bulletin-problems">
              <h3 id="bulletin-problems">发现实质性问题 <span className="num">{view.problems.length}</span> 篇</h3>
              <p className="bulletin-note">
                已公示的 Lean 确认（L2），未经人工核实，尚未联系作者。
                {view.early > 0 && <>含早期结果 {view.early} 篇：内部流水线的 Lean 证伪，没走本台两版等价。</>}
              </p>
              <ol className="bulletin-list">
                {view.problems.slice(0, PROBLEM_LIMIT).map((p) => (
                  <li key={p.paper} className="bulletin-row" data-stage={p.stage}>
                    <div className="bulletin-main">
                      <Link to={'/findings?paper=' + encodeURIComponent(p.paper)} onClick={close} className="bulletin-paper">
                        <MathText text={p.title || p.paper} inline />
                      </Link>
                      <span className="bulletin-sub">
                        {p.label && <><MathText text={p.label} inline /> · </>}
                        {p.users.length > 0
                          ? p.users.map((u, i) => <span key={u}>{i > 0 && '、'}<Who user={u} close={close} /></span>)
                          : p.paper}
                      </span>
                    </div>
                    <Tag tag={STAGE_TAG[p.stage === 'early' ? 'early' : 'published']} className="bulletin-tag" />
                  </li>
                ))}
              </ol>
              <Link to="/findings" onClick={close} className="bulletin-more">
                {[more > 0 && '还有 ' + more + ' 篇已公示', view.pending > 0 && '另有 ' + view.pending + ' 篇等 AI 复核定性']
                  .filter(Boolean).join('，') || '证据都在问题页'}，去看全部 <ArrowRight size={14} />
              </Link>
            </section>
          )}
        </div>

        <footer className="bulletin-foot">
          <label className="bulletin-mute">
            <input type="checkbox" checked={mute} onChange={(event) => { touched.current = true; setMute(event.target.checked) }} />
            不再提醒
          </label>
          <button type="button" className="bulletin-ok" onClick={close}>知道了</button>
        </footer>
      </div>
      </div>
      <canvas ref={canvasRef} className="bulletin-canvas" aria-hidden="true" />
    </dialog>
  )
}
