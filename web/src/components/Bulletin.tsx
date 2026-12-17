import { useEffect, useMemo, useRef, useState, type ReactNode } from 'react'
import { Link } from 'react-router-dom'
import { ArrowRight, Crown, X } from 'lucide-react'
import Avatar from './Avatar'
import BrandMark from './BrandMark'
import { useLang, useT } from '../lib/i18n'
import MathText from './MathText'
import Tag from './Tag'
import { useData } from '../lib/useData'
import { cachedData } from '../lib/data'
import { cnToday, DAY } from '../lib/activity'
import type { BulletinData, DataName } from '../lib/types'
import { fmtTime } from './ErrorBar'
import { snapshot } from '../lib/content'
import { fmtInt } from '../lib/format'
import { burst } from '../lib/burst'
import { userPath } from '../lib/site'
import {
  KIND_SHORT_EN, bulletinDue, bulletinMuted, hunters, latestActivity, markBulletinSeen, problemRows, setBulletinMuted, weeklyTop,
  type ProblemRow,
} from '../lib/bulletin'
import type { Tag as TagType } from '../lib/desk'
import '../styles/bulletin.css'

// 公告栏只读 data/bulletin.json（十几 KB，发布时也写进了每个页面），不为几行字去下整份论文表。
// 离线快照里没有这份派生文件，从打包的原文件拼。
const NAMES: readonly DataName[] = snapshot ? ['lean_credits', 'tasks', 'activity', 'overview', 'findings'] : ['bulletin']
const PROBLEM_LIMIT = 4

/** 和问题页的叫法一致：已公示的是 Lean 确认（L2）；早期结果（AI4math）保留来源标签。 */
const STAGE_TAG: Record<Exclude<ProblemRow['stage'], 'pending'>, TagType> = {
  published: { label: 'Lean 确认', tone: 'vermilion' },
  early: { label: '早期结果', tone: 'neutral' },
}
const STAGE_TAG_EN: typeof STAGE_TAG = {
  published: { label: 'Lean-confirmed', tone: 'vermilion' },
  early: { label: 'Early result', tone: 'neutral' },
}

/** 烟花在面板落地的那一刻放（和 bulletin.css 的 --impact 对齐）。 */
const IMPACT_MS = 290
// 品牌四色里的三色：朱砂红、矿物绿、旧纸米白（松墨黑是底色，撒出去看不见）。
const FX_COLORS = ['--vermilion', '--mineral']
const FX_EXTRA = ['#efeadc', '#e05a47', '#efeadc']

const local = (): Storage | undefined => { try { return window.localStorage } catch { return undefined } }
const session = (): Storage | undefined => { try { return window.sessionStorage } catch { return undefined } }
const md = (date: string): string => date.slice(5)

function Who({ user, close }: { user: string; close: () => void }) {
  return <Link to={userPath(user)} onClick={close} className="bulletin-who">@{user}</Link>
}

function Waiting({ rows }: { rows: number }) {
  return (
    <section className="bulletin-wait" aria-hidden="true">
      {Array.from({ length: rows }, (_, i) => <div key={i} className="skeleton" />)}
    </section>
  )
}

/**
 * 公告栏弹窗：进站自动弹一次（每次访问一次；勾了「不再提醒」就不再自动弹），
 * 顶栏的「公告栏」可以随时再打开（forced）。
 * 数据进站就备好（平时就在页面里），点开当场有内容。自动弹用页面里带的数据就行（最多旧 1 小时，随后自动换新），三块都没内容就不弹；
 * 用户自己点的立刻弹出，万一数据还没到就先占位，不能让人点了没反应。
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
  const lang = useLang()
  const t = useT()
  const want = !snapshot || forced || open
  const { data: loaded, loading, error, stale, retry } = useData(want ? NAMES : [], want ? NAMES : [])
  // 切换那一帧 useData 还没给出时，先用这次会话里已有的。
  const data: Partial<BulletinData> | null = snapshot
    ? (want && NAMES.every((n) => loaded[n] != null) ? loaded as Partial<BulletinData> : null)
    : loaded.bulletin ?? cachedData('bulletin') ?? null
  const failed = error && !loading
  const waiting = !data && !failed

  // 重开时按当前北京时间算，跨零点一直没关也要更新。访问个人页后优先用更新的完整记录。
  const today = cnToday()
  const scores = latestActivity(data?.activity, snapshot ? undefined : cachedData('activity'))
  const week = useMemo(() => weeklyTop(scores, today), [scores, today])
  useEffect(() => {
    if (!open || snapshot) return
    const midnight = today + DAY - 8 * 3_600_000
    const timer = window.setTimeout(retry, midnight - Date.now())
    return () => window.clearTimeout(timer)
  }, [open, today, retry])

  const view = useMemo(() => {
    const problems = problemRows(data?.overview, data?.findings, data?.lean_credits, data?.tasks)
    return {
      hunters: hunters(data?.lean_credits, data?.tasks),
      // 还在等审计台 AI 定性的不能叫「实质性」：这里只列已公示的（和 problemStages().published 同一批），其余只报篇数。
      problems: problems.filter((p) => p.stage !== 'pending'),
      early: problems.filter((p) => p.stage === 'early').length,
      pending: problems.filter((p) => p.stage === 'pending').length,
    }
  }, [data?.lean_credits, data?.tasks, data?.overview, data?.findings])
  const empty = !view.hunters.length && !week && !view.problems.length
  // 自动弹要有数据；还在取时先等着。
  const ready = !loading && (error || NAMES.every((n) => loaded[n] != null))

  useEffect(() => {
    if (open) return
    touched.current = false
    if (forced) {
      // 在同一个标签页里隔很久重开时，先展示已有内容，再核对数据。刚发布的内嵌数据会直接复用。
      if (!snapshot && data && !loading && !error) retry()
      // 自动弹之前就点了顶栏按钮：这也算这次访问弹过了，关掉后不再自动弹一遍。
      if (due) markBulletinSeen(session())
      setDue(false)
      setMute(bulletinMuted(local()))
      setOpen(true)
      return
    }
    // 页面里带的那份没内容、随后联网取到了，还可以弹。
    if (!due || !ready || (empty && !error)) return
    setDue(false)
    // 有数据没取到、或深链直接打开了抽屉时不自动弹；这次不算弹过，下次进站再弹。
    // 深链要开报告抽屉（?archive=）时也不弹：抽屉的数据可能比公告晚到，会叠在一起。
    if (error || document.querySelector('dialog[open]') || new URLSearchParams(window.location.search).has('archive')) return
    markBulletinSeen(session())
    setMute(false)
    setOpen(true)
  }, [open, ready, forced, due, empty, error, data, loading, retry])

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
    const colors = [...FX_COLORS.map((name) => style.getPropertyValue(name).trim()).filter(Boolean), ...FX_EXTRA]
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
  const more = view.problems.length - PROBLEM_LIMIT
  const stageTag = lang === 'en' ? STAGE_TAG_EN : STAGE_TAG
  const kindName = (kind: string) => lang === 'en' ? KIND_SHORT_EN[kind] ?? kind : kind
  const moreText = lang === 'en'
    ? [more > 0 && more + ' more published', view.pending > 0 && view.pending + ' more awaiting AI review']
      .filter(Boolean).join(', ') || 'All the evidence is on the findings page'
    : [more > 0 && '还有 ' + more + ' 篇已公示', view.pending > 0 && '另有 ' + view.pending + ' 篇等 AI 复核定性']
      .filter(Boolean).join('，') || '证据都在问题页'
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
      <div className="bulletin-seal" aria-hidden="true"><BrandMark /></div>
      <div className="bulletin-frame">
      <div className="bulletin-panel">
        <header className="bulletin-head">
          <span className="bulletin-stamp">{t<ReactNode>('号外', <><b>⊢</b> EXTRA</>)}</span>
          <h2 id="bulletin-title">{t('审计台公告栏', 'Desk Bulletin')}</h2>
          <button type="button" className="bulletin-x" onClick={close} aria-label={t('关闭公告栏', 'Close bulletin')}><X size={18} /></button>
        </header>

        <div className="bulletin-body scroll-thin">
          <p className="sr-only" role="status">{waiting ? t('正在加载公告', 'Loading the bulletin') : ''}</p>
          {failed && (
            <p className="bulletin-note bulletin-failed" role="alert">
              {!data ? t('公告没取到，请检查网络。', 'The bulletin did not load. Check your connection.')
                : stale ? t('网络没连上，下面是 ' + fmtTime(stale) + ' 的数据，可能不是最新。', 'You seem to be offline. This is from ' + fmtTime(stale) + ' and may be out of date.')
                  : t('网络没连上，下面的可能不是最新。', 'You seem to be offline. This may be out of date.')}
              <button type="button" onClick={() => {
                // 重试时这个按钮会消失，先把焦点交给「知道了」。
                dialogRef.current?.querySelector<HTMLElement>('.bulletin-ok')?.focus({ preventScroll: true })
                retry()
              }}>{t('重试', 'Retry')}</button>
            </p>
          )}
          {data && empty && <p className="bulletin-note">{t('暂时没有新公告。', 'Nothing new right now.')}</p>}

          {waiting && <Waiting rows={6} />}
          {view.hunters.length > 0 && (
            <section data-bulletin="hunters" aria-labelledby="bulletin-hunters">
              <h3 id="bulletin-hunters">{t('赏金猎人', 'Bounty hunters')}</h3>
              <p className="bulletin-note">{t('在知名作者、里程碑论文上拿到分的人，按分数排。', 'People who scored on papers by well-known authors or landmark papers, by points.')}</p>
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
                        {h.kinds.map(kindName).join(' · ')}{h.citations > 0 && <> · {t('引用', 'cited')} {fmtInt(h.citations)}</>}
                      </span>
                    </div>
                    <span className="bulletin-score num">+{fmtInt(h.points)}<small>{t('分', 'pts')}</small></span>
                  </li>
                ))}
              </ol>
            </section>
          )}

          {week && (
            <section data-bulletin="week" aria-labelledby="bulletin-week">
              <h3 id="bulletin-week">{lang === 'en' ? 'Top scorers ' + (week.label === '本周' ? 'this week' : 'last week') : week.label + '得分王'}</h3>
              <p className="bulletin-note">
                {lang === 'en'
                  ? <>{md(week.from)} to {md(week.to)}, Beijing time, weeks start on Monday.</>
                  : <>{md(week.from)} 至 {md(week.to)}，北京时间，周一起算。</>}
              </p>
              <ol className="bulletin-podium">
                {week.rows.map((r, i) => (
                  <li key={r.user} data-rank={i + 1}>
                    <span className="bulletin-rank num">{i === 0 ? <Crown size={16} aria-label={t('第 1 名', 'No. 1')} /> : i + 1}</span>
                    <Avatar user={r.user} size={i === 0 ? 34 : 26} />
                    <Who user={r.user} close={close} />
                    <span className="bulletin-score num">{fmtInt(r.points)}<small>{t('分', 'pts')}</small></span>
                  </li>
                ))}
              </ol>
            </section>
          )}

          {view.problems.length > 0 && (
            <section data-bulletin="problems" aria-labelledby="bulletin-problems">
              <h3 id="bulletin-problems">{lang === 'en'
                ? <>Substantive problems in <span className="num">{view.problems.length}</span> papers</>
                : <>发现实质性问题 <span className="num">{view.problems.length}</span> 篇</>}</h3>
              <p className="bulletin-note">
                {t('已公示的 Lean 确认（L2），未经人工核实，尚未联系作者。',
                  'Published and Lean-confirmed (L2): not verified by a human, authors not yet contacted. ')}
                {view.early > 0 && (lang === 'en'
                  ? <>Includes {view.early} early results: Lean refutations from an internal pipeline that did not go through the desk’s two-version equivalence check.</>
                  : <>含早期结果 {view.early} 篇：内部流水线的 Lean 证伪，没走本台两版等价。</>)}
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
                    <Tag tag={stageTag[p.stage === 'early' ? 'early' : 'published']} className="bulletin-tag" />
                  </li>
                ))}
              </ol>
              <Link to="/findings" onClick={close} className="bulletin-more">
                {moreText}{t('，去看全部', ' · see all')} <ArrowRight size={14} />
              </Link>
            </section>
          )}
        </div>

        <footer className="bulletin-foot">
          <label className="bulletin-mute">
            <input type="checkbox" checked={mute} onChange={(event) => { touched.current = true; setMute(event.target.checked) }} />
            {t('不再提醒', 'Don’t show again')}
          </label>
          <button type="button" className="bulletin-ok" onClick={close}>{t('知道了', 'Got it')}</button>
        </footer>
      </div>
      </div>
      <canvas ref={canvasRef} className="bulletin-canvas" aria-hidden="true" />
    </dialog>
  )
}
