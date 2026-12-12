import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { Link, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { reservedBy } from '../lib/desk'
import { fmtInt, num, relTime, str, term } from '../lib/format'
import {
  cnToday,
  filterPeople,
  findPerson,
  fmtScore,
  heatCells,
  peopleOf,
  type Person,
} from '../lib/activity'
import { compositionFor } from '../lib/score'
import Section from '../components/Section'
import PageHero from '../components/PageHero'
import Avatar from '../components/Avatar'
import Drawer from '../components/Drawer'
import SearchInput from '../components/SearchInput'
import Pagination from '../components/Pagination'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import Readout from '../components/Readout'
import Heatmap from '../components/Heatmap'
import PioneerBadge, { pioneerNo } from '../components/PioneerBadge'
import MathText from '../components/MathText'
import { REPO } from '../lib/site'
import type { LeaderboardEntry } from '../lib/types'

/** 「这是我」记在本机：网站是静态的，认不出登录的 GitHub 账号。 */
const ME_KEY = 'desk-me'
const PAGE_SIZE = 20

type RankedEntry = LeaderboardEntry & { rank: number }

interface DoingRowData {
  id: string
  at: string
  title: string
  dirName: string
  status: string
  statusLabel: string
}

const readMe = (): string => {
  try {
    return localStorage.getItem(ME_KEY) || ''
  } catch {
    return '' // 隐私模式读不了，就当没有
  }
}

const saveMe = (user: string): void => {
  try {
    localStorage.setItem(ME_KEY, user)
  } catch {
    // 隐私模式存不了，就算了
  }
}

const stamp = (iso: string): number => {
  const t = Date.parse(iso)
  return Number.isFinite(t) ? t : 0
}

/**
 * 用户页：选中的人按天热力图、个人资料、手上正在领的论文，以及所有用户的列表。
 * 选人只改 ?u= 并用 replaceState 替换历史，返回键不会把人一个个退回去。
 */
export default function User() {
  const { data, loading, error, retry } = useData(
    ['activity', 'leaderboard', 'tasks', 'claims', 'directions', 'badges', 'lean_credits'],
    ['activity'],
  )
  const [params, setParams] = useSearchParams()
  const [me, setMe] = useState<string>(readMe)
  const [peopleQ, setPeopleQ] = useState('')
  const [claimQ, setClaimQ] = useState('')
  const [page, setPage] = useState(1)
  const [allOpen, setAllOpen] = useState(false)
  const profileRef = useRef<HTMLElement | null>(null)
  const jumped = useRef(false)

  const people = useMemo(
    () => peopleOf(data.activity, data.leaderboard, data.claims),
    [data.activity, data.leaderboard, data.claims],
  )

  // ?u= 优先；没有就默认显示「我」；都没有就不显示个人区块，只列所有用户。
  const current = useMemo(
    () => findPerson(people, params.get('u')) ?? findPerson(people, me),
    [people, params, me],
  )
  const name = current?.user

  const board = useMemo<RankedEntry[]>(
    () => (data.leaderboard || []).filter((b) => num(b.points) > 0).map((b, i) => ({ ...b, rank: i + 1 })),
    [data.leaderboard],
  )
  const boardByUser = useMemo(() => new Map(board.map((b) => [term(b.user), b])), [board])
  const badgeByUser = useMemo(
    () => new Map((data.badges || []).filter((b) => b.badge === 'pioneer').map((b) => [term(b.user), b])),
    [data.badges],
  )

  const entry = useMemo(() => (name ? boardByUser.get(term(name)) : undefined), [name, boardByUser])
  const pioneer = useMemo(() => (name ? badgeByUser.get(term(name)) : undefined), [name, badgeByUser])
  const heat = useMemo(() => (current ? heatCells(current.days, cnToday()) : null), [current])
  const composition = useMemo(
    () => (name ? compositionFor(data.lean_credits, name, entry?.lean) : null),
    [name, data.lean_credits, entry],
  )

  // 手上正在领的论文：只算当前用户，按领取时间倒序。
  const doing = useMemo<DoingRowData[]>(() => {
    if (!name) return []
    const who = term(name)
    const titles = new Map<string, string>()
    const topics = new Map<string, string>()
    for (const task of data.tasks || []) {
      titles.set(task.id, str(task.title))
      topics.set(task.id, str(task.topic))
    }
    const dirNames = new Map((data.directions || []).map((d) => [d.id, str(d.name)]))
    return Object.entries(data.claims || {})
      .filter(
        ([, claim]) =>
          ((claim.status === 'claimed' || claim.status === 'check') && term(claim.user || claim.auditors?.[0]) === who) ||
          (!!reservedBy(claim) && (claim.leads || []).length > 0 && (claim.reserved?.users || []).some((u) => term(u) === who)),
      )
      .map(([id, claim]) => ({
        id,
        at: str(claim.at),
        title: titles.get(id) || '',
        dirName: dirNames.get(topics.get(id) || '') || '',
        status: str(claim.status),
        statusLabel: reservedBy(claim)
          ? '优先形式化到 ' + str(claim.reserved?.until).slice(5, 10)
          : claim.status === 'check' ? '等交叉复核' : claim.check_for ? '交叉复核中' : '审计中',
      }))
      .sort((a, b) => stamp(b.at) - stamp(a.at))
  }, [name, data.claims, data.tasks, data.directions])

  const hits = useMemo(() => {
    const needle = claimQ.trim().toLowerCase()
    return needle ? doing.filter((r) => (r.id + ' ' + r.title).toLowerCase().includes(needle)) : doing
  }, [doing, claimQ])
  const pages = Math.max(1, Math.ceil(hits.length / PAGE_SIZE))
  const safePage = Math.min(page, pages)
  const pageRows = hits.slice((safePage - 1) * PAGE_SIZE, safePage * PAGE_SIZE)

  const peopleHits = useMemo(() => filterPeople(people, peopleQ), [people, peopleQ])
  const isMe = !!name && !!term(me) && term(me) === term(name)

  const remember = useCallback((user: string) => {
    saveMe(user)
    setMe(user)
  }, [])

  const pick = useCallback(
    (user: string) => {
      jumped.current = true
      setParams(
        (prev) => {
          const next = new URLSearchParams(prev)
          next.set('u', user)
          return next
        },
        { replace: true },
      )
    },
    [setParams],
  )

  // 点选后选中的人要滚进视野；等新的人渲染出来再滚，否则滚的是旧高度。
  useEffect(() => {
    if (!jumped.current || !name) return
    jumped.current = false
    const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches
    profileRef.current?.scrollIntoView({ behavior: reduce ? 'auto' : 'smooth', block: 'start' })
  }, [name])

  // AppShell 在本页挂载后按路由重设标题（父组件 effect 晚于子组件），
  // 所以这里下一帧再写，选中用户时标题才是「@user · 用户」。
  useEffect(() => {
    if (!name) return
    const frame = requestAnimationFrame(() => {
      document.title = '@' + name + ' · 用户 · Paper Audit Desk'
    })
    return () => cancelAnimationFrame(frame)
  }, [name])

  const searchClaims = useCallback((value: string) => {
    setClaimQ(value)
    setPage(1)
  }, [])

  const partsText = (composition?.parts || [])
    .map((part) => part.label + ' ' + fmtInt(part.count) + ' ' + part.unit)
    .join(' · ')

  return (
    <div data-user-page>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}

      <PageHero
        title={<>用户</>}
        lede={
          <>
            每个格子是当天得的 Lean 分，全年加起来就是贡献榜上的总分。审完一篇在最后一条证明或证伪通过那天得分；主定理在证明通过那天得分；找到的问题在第二版证明等价那天到账。按北京时间计日，每小时更新。
          </>
        }
      />

      <div className="wrap">
        {loading && !data.activity ? (
          <div className="pt-10 md:pt-16"><Skeleton rows={3} height={76} /></div>
        ) : (
          <>
            {current && heat && (
              <section
                ref={profileRef}
                className="scroll-mt-28 pt-10 md:pt-16"
                aria-labelledby="profile-name"
                data-user-profile={current.user}
              >
                <div className="flex items-center gap-4 md:gap-5">
                  <Avatar user={current.user} size={64} />
                  <div className="min-w-0 flex-1">
                    <h2 id="profile-name" className="display flex min-w-0 items-center gap-2 text-2xl md:text-3xl">
                      <span className="min-w-0 truncate" title={'@' + current.user}>@{current.user}</span>
                      {pioneer && <PioneerBadge no={pioneer.no} />}
                    </h2>
                    <p className="mt-2 flex flex-wrap items-baseline gap-x-2 gap-y-1 text-xs leading-6 text-dim">
                      {entry && (
                        <>
                          <span>贡献榜第 <span className="num">{num(entry.rank)}</span> 名</span>
                          <span aria-hidden="true">·</span>
                        </>
                      )}
                      {pioneer && (
                        <>
                          <span>审计先驱者 <span className="num">{pioneerNo(pioneer.no)}</span></span>
                          <span aria-hidden="true">·</span>
                        </>
                      )}
                      <a className="hover:text-ink hover:underline" href={'https://github.com/' + encodeURIComponent(current.user)} target="_blank" rel="noreferrer">
                        GitHub 主页
                      </a>
                      <span aria-hidden="true">·</span>
                      <a
                        className="hover:text-ink hover:underline"
                        href={'https://github.com/' + REPO + '/issues?q=' + encodeURIComponent('author:' + current.user)}
                        target="_blank"
                        rel="noreferrer"
                      >
                        全部 issue
                      </a>
                      <span aria-hidden="true">·</span>
                      {isMe ? (
                        <span>这是你，打开「用户」默认显示</span>
                      ) : (
                        <button type="button" className="link-quiet" onClick={() => remember(current.user)}>
                          这是我（以后默认显示）
                        </button>
                      )}
                    </p>
                  </div>
                </div>

                <div className="mt-6 grid grid-cols-2 gap-3 md:grid-cols-4">
                  <Readout value={fmtInt(entry ? num(entry.points) : current.total)} label="总分（Lean）" />
                  <Readout value={entry ? '第 ' + num(entry.rank) + ' 名' : '未上榜'} label="贡献榜" />
                  <Readout value={fmtInt(current.daysScored)} label="得分天数" />
                  <Readout value={fmtScore(heat.max)} label="单日最高" />
                </div>

                <p className="mt-4 text-xs leading-6 text-dim">
                  {partsText ? '得分构成：' + partsText : '还没有 Lean 得分：形式化要审核冻结之后才算分。'}
                </p>
              </section>
            )}

            {current && heat && (
              <Section id="heat" title="过去一年" hint={<span>过去一年得 {fmtScore(heat.total)} 分</span>}>
                <Heatmap user={current.user} heat={heat} />
              </Section>
            )}

            {current && (
              <Section
                id="doing"
                title="手上正在领的论文"
                hint={<span>领取 24 小时内有效；停收前卡在交叉复核的论文优先形式化到 12-19</span>}
                actions={
                  doing.length > 5 ? (
                    <button
                      type="button"
                      className="link-quiet text-base"
                      aria-haspopup="dialog"
                      onClick={() => setAllOpen(true)}
                    >
                      查看全部 {doing.length} 篇
                    </button>
                  ) : null
                }
              >
                {loading && !data.claims ? (
                  <Skeleton rows={3} height={56} />
                ) : doing.length ? (
                  <div>{doing.slice(0, 5).map((row) => <DoingRow key={row.id} row={row} />)}</div>
                ) : (
                  <p className="py-4 text-base text-dim">现在手上没有领着的论文。</p>
                )}
              </Section>
            )}

            <Section
              id="people"
              title="所有用户"
              hint={<span>{peopleQ ? peopleHits.length + ' 人匹配' : people.length + ' 人'}</span>}
            >
              <SearchInput
                value={peopleQ}
                onChange={setPeopleQ}
                label="搜索用户"
                placeholder="输入 GitHub 用户名"
                className="mb-4 max-w-md"
              />
              {!current && people.length > 0 && (
                <p className="mb-4 text-xs leading-6 text-dim">
                  找到你自己，点名字选中，再点个人资料里的「这是我」，以后打开「用户」就默认显示你的热力图。
                </p>
              )}
              {people.length === 0 ? (
                <p className="py-4 text-base text-dim">
                  还没有人交过 Lean 形式化，也没有人上贡献榜。去加入页领一篇论文，你的第一个格子就从这里开始。
                </p>
              ) : peopleHits.length === 0 ? (
                <p className="py-4 text-base text-dim">没有匹配的用户。</p>
              ) : (
                <div className="flex flex-wrap gap-2">
                  {peopleHits.map((person) => (
                    <UserPick
                      key={person.user}
                      person={person}
                      active={!!name && term(name) === term(person.user)}
                      onPick={pick}
                    />
                  ))}
                </div>
              )}
            </Section>
          </>
        )}
      </div>

      <Drawer open={allOpen} title={'@' + (name || '') + ' 正在领的论文 · ' + doing.length + ' 篇'} onClose={() => setAllOpen(false)}>
        <SearchInput
          value={claimQ}
          onChange={searchClaims}
          label="搜索领取的论文"
          placeholder="搜索编号或标题"
          className="mb-3"
        />
        {pageRows.map((row) => <DoingRow key={row.id} row={row} />)}
        {hits.length === 0 && <p className="py-3 text-base text-dim">没有匹配的论文。</p>}
        <Pagination page={safePage} pages={pages} total={hits.length} unit="篇" onChange={setPage} />
      </Drawer>
    </div>
  )
}

/** 用户选择器的胶囊：点一下就是选中这个人，当前选中用 aria-pressed 标出来。 */
function UserPick({ person, active, onPick }: { person: Person; active: boolean; onPick: (user: string) => void }) {
  return (
    <button
      type="button"
      aria-pressed={active}
      data-user={person.user}
      onClick={() => onPick(person.user)}
      className={
        'flex items-center gap-2 rounded-full border py-1 pl-1 pr-3 text-sm transition-colors ' +
        (active ? 'border-mineral bg-surface-2' : 'border-line bg-surface hover:bg-surface-2')
      }
    >
      <Avatar user={person.user} size={26} />
      <span className="max-w-[9rem] truncate" title={'@' + person.user}>@{person.user}</span>
      <span className="num text-[11px] text-dim">{fmtInt(person.total)} 分</span>
    </button>
  )
}

/** 正在领的一行：论文标题进审计结果，行尾给相对时间。 */
function DoingRow({ row }: { row: DoingRowData }) {
  return (
    <div data-doing-row data-status={row.status} className="border-b border-line py-3">
      <div className="flex items-start gap-3">
        <div className="min-w-0 flex-1">
          <Link
            to={'/results?paper=' + encodeURIComponent(row.id)}
            className="flex min-w-0 items-baseline gap-2 hover:underline"
            title={row.title || row.id}
          >
            <span className="num shrink-0 text-xs text-dim">{row.id}</span>
            <span className="min-w-0 truncate text-base"><MathText text={row.title || '（标题待补）'} /></span>
          </Link>
          <p className="mt-1 text-xs leading-5 text-dim">
            <span className="text-amber">{row.statusLabel}</span>
            {row.dirName ? <span> · {row.dirName}</span> : null}
          </p>
        </div>
        <span data-rel-time className="num shrink-0 text-xs text-dim" title={row.at}>{relTime(row.at)}</span>
      </div>
    </div>
  )
}
