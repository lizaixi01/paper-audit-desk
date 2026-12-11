import { useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { ArrowRight, FileCode, HandHeart, Megaphone, Scale, Server, Share2, Wrench } from 'lucide-react'
import { useData } from '../lib/useData'
import { fmtDate, fmtInt, num, str, term } from '../lib/format'
import { AI4MATH_NOTE, BOUNTY_TIERS, compositionFor, SCORE_RULES, type Composition } from '../lib/score'
import Section from '../components/Section'
import PageHero from '../components/PageHero'
import HeroReadouts from '../components/HeroReadouts'
import Avatar from '../components/Avatar'
import Drawer from '../components/Drawer'
import SearchInput from '../components/SearchInput'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import ScoreBreakdown from '../components/ScoreBreakdown'
import PioneerBadge, { pioneerNo } from '../components/PioneerBadge'
import RecentClaims from '../components/RecentClaims'
import AgentBoard from '../components/AgentBoard'
import { GITHUB, helpIssueUrl, SITE, userPath } from '../lib/site'
import type { Badge, LeaderboardEntry } from '../lib/types'

const HELPS: Array<{
  icon: typeof HandHeart
  title: string
  text: string
  label: string
  to?: string
  href?: string
}> = [
  {
    icon: HandHeart,
    title: '形式化论文',
    text: '选一个方向领一篇，把 Lean 提示词交给任何 AI，让它把论文的结论忠实地写成 Lean 命题并提交。赏金榜上的知名论文分数翻倍。',
    to: '/join',
    label: '去加入',
  },
  {
    icon: FileCode,
    title: 'Lean 形式化',
    text: '把论文的结论写成 Lean 命题（不写证明），用 desk.py formalise 提交，有反例就一起附上。审核、第二版和等价都由审计台 AI 做。找到一个确认的问题 25 分 × 赏金。',
    href: SITE + '/prompt/lean-zh.md',
    label: '看 Lean 提示词',
  },
  {
    icon: Megaphone,
    title: '推荐论文',
    text: '把还没人审过的数学、理论计算机论文推荐给审计台：机器人查重、查分类，审计台 AI 读摘要判断能不能用 Lean 审计，能才进待领池。',
    to: '/recommend',
    label: '推荐一篇',
  },
  {
    icon: Scale,
    title: '完善评分规则',
    text: '觉得计分不公平、能被刷分，或者想加新的奖励（比如交叉复核、找出误报）？提建议，讨论后写进规则。',
    href: helpIssueUrl('[规则建议] ', '现在的规则哪里不合理，建议怎么改：\n\n'),
    label: '提建议',
  },
  {
    icon: Wrench,
    title: '开发与维护',
    text: '网站、机器人、审计提示词和 Lean 检查流程都在本仓库，开源。修 bug、加功能、改文档都欢迎。',
    href: GITHUB + '/issues',
    label: '看 issue',
  },
  {
    icon: Server,
    title: '服务器与稳定性',
    text: '缺能长时间跑 Lean 的机器（32 GB 内存以上），也缺人帮忙盯 GitHub Actions、Pages 和机器人故障。',
    href: helpIssueUrl('[帮忙] 服务器与稳定性', '我能提供 / 我能帮忙：\n\n'),
    label: '我能帮忙',
  },
  {
    icon: Share2,
    title: '宣传推广',
    text: '把审计台分享给数学、计算机方向的同学和老师；写介绍、做视频、在群里拉人都算。',
    href: helpIssueUrl('[帮忙] 宣传推广', '我打算在哪里、怎么宣传：\n\n'),
    label: '报名',
  },
]

const githubUrl = (user: string): string => 'https://github.com/' + encodeURIComponent(user)

export default function Community() {
  const { data, loading, error, retry } = useData(
    ['leaderboard', 'badges', 'lean_credits', 'agents'],
    ['leaderboard', 'badges'],
  )
  const [rankQ, setRankQ] = useState('')
  const [allQ, setAllQ] = useState('')
  const [allRank, setAllRank] = useState(false)
  const [rulesOpen, setRulesOpen] = useState(false)

  const view = useMemo(() => {
    const board = (data.leaderboard || [])
      .filter((b) => num(b.points) > 0)
      .map((b, i) => ({ ...b, rank: i + 1 }))
    const pioneers = (data.badges || [])
      .filter((b) => b.badge === 'pioneer')
      .sort((a, b) => num(a.no) - num(b.no))
    const pioneerByUser = new Map(pioneers.map((b) => [term(b.user), b]))
    const credits = data.lean_credits ?? null
    // 每行只算一次，搜索 / 抽屉复用同一份组成。
    const compositionByUser = new Map(
      board.map((b) => [term(b.user), compositionFor(credits, b.user, b.lean)]),
    )
    return { board, pioneers, pioneerByUser, compositionByUser }
  }, [data])

  const { board, pioneers, pioneerByUser, compositionByUser } = view
  const q = term(rankQ)
  const rankHits = board.filter((b) => !q || term(b.user).includes(q))
  // 抽屉里单独搜索：在抽屉里输入不该把背后的榜单也过滤掉。
  const allQuery = term(allQ)
  const allHits = board.filter((b) => !allQuery || term(b.user).includes(allQuery))

  const openAll = () => {
    setAllQ('')
    setAllRank(true)
  }

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}

      <PageHero
        title="贡献榜"
        lede={
          <>
            所有人一视同仁，只算按现在流程得的 Lean 分：形式化一篇 5（按覆盖率）、找到一个确认的问题 25、证明一条成立 3，知名论文全部 × 赏金（引用 ≥100 ×3，≥50 ×2）。审核、第二版和等价由审计台 AI 做，不计分。点名字看个人页的热力图。
          </>
        }
        aside={
          <HeroReadouts
            label="贡献榜读数"
            items={[
              { value: loading && !data.leaderboard ? '—' : board.length, label: '人上榜' },
              { value: loading && !data.badges ? '—' : pioneers.length, label: '位审计先驱者', tone: 'vermilion' },
            ]}
          />
        }
      />

      <div className="wrap">
        <Section
          id="rank"
          title="贡献榜"
          hint={<span>{q ? rankHits.length + ' 条匹配' : board.length + ' 人上榜'}</span>}
          actions={
            <>
              <button
                type="button"
                className="link-quiet text-base"
                aria-haspopup="dialog"
                onClick={() => setRulesOpen(true)}
              >
                计分规则
              </button>
              {board.length > 5 && (
                <button type="button" className="link-quiet text-base" onClick={openAll}>
                  查看全部 {board.length} 人 →
                </button>
              )}
            </>
          }
        >
          <SearchInput value={rankQ} onChange={setRankQ} label="搜索贡献榜" placeholder="搜索 GitHub 用户名" className="mb-4 max-w-md" />
          {loading && !data.leaderboard ? <Skeleton rows={5} /> : (
            <div>
              {rankHits.slice(0, q ? undefined : 5).map((b: LeaderboardEntry & { rank?: number }) => (
                <LeaderRow
                  key={b.user}
                  entry={b}
                  pioneer={pioneerByUser.get(term(b.user))}
                  composition={compositionByUser.get(term(b.user))}
                />
              ))}
              {rankHits.length === 0 && (
                <p className="py-4 text-base text-dim">{q ? '没有匹配的用户。' : '还没有人上榜。交 Lean 形式化、审核、证明或证伪，就会出现在这里。'}</p>
              )}
            </div>
          )}
        </Section>

        <AgentBoard data={data.agents} loading={loading} />

        <Section
          id="pioneers"
          title="审计先驱者"
          hint={<span>{pioneers.length} 位 · 2026-12-10 前交过 Python 审计</span>}
        >
          {pioneers.length ? (
            <div className="grid min-w-0 grid-cols-1 gap-8 lg:grid-cols-[190px_minmax(0,1fr)] lg:items-start">
              <p className="order-1 min-w-0 max-w-2xl text-pretty text-base leading-8 text-dim lg:col-start-2 lg:row-start-1">
                2026-12-10 审计台改为只收 Lean。在这之前交过 Python 审计、或停收时正在审计的每一位，永久获得这个头衔；Python 时期的工作不再计分，以这枚勋章作为荣誉。
              </p>
              <div className="order-2 flex w-full min-w-0 flex-col items-center gap-3 border border-line bg-surface p-4 lg:col-start-1 lg:row-span-2 lg:row-start-1 lg:self-start">
                <PioneerBadge variant="large" />
                <p className="num text-[11px] tracking-wide text-dim">2026-12-10 授予</p>
              </div>
              <ul className="order-3 grid min-w-0 grid-cols-1 gap-px border border-line bg-line sm:grid-cols-2 lg:col-start-2 lg:row-start-2">
                {pioneers.map((b: Badge) => (
                  <li key={b.user} className="min-w-0 bg-bg">
                    <a
                      className="flex h-full min-w-0 items-start gap-3 p-4 transition-colors hover:bg-surface-2 motion-reduce:transition-none"
                      href={githubUrl(b.user)}
                      target="_blank"
                      rel="noreferrer"
                    >
                      <Avatar user={b.user} size={40} />
                      <span className="flex min-w-0 flex-1 flex-col">
                        <span className="flex min-w-0 items-baseline gap-2">
                          <span className="num shrink-0 text-[11px] text-dim">{pioneerNo(b.no)}</span>
                          <span className="min-w-0 flex-1 truncate text-base" title={'@' + b.user}>@{b.user}</span>
                        </span>
                        {str(b.note) && (
                          <span className="mt-1 block text-xs leading-5 text-dim [overflow-wrap:anywhere]">{b.note}</span>
                        )}
                        <span className="num mt-auto block pt-1 text-[11px] text-dim">{fmtDate(b.since)} 授予</span>
                      </span>
                    </a>
                  </li>
                ))}
              </ul>
            </div>
          ) : (
            <p className="text-base text-dim">暂无记录。</p>
          )}
        </Section>

        <RecentClaims ready={!loading} />

        <Section id="help" title="一起来做" hint={<span>不只审计，下面每一项都缺人</span>}>
          <div className="grid gap-px bg-line md:grid-cols-2 xl:grid-cols-4">
            {HELPS.map((h, i) => {
              const Icon = h.icon
              return (
                <article
                  key={h.title}
                  className={`flex flex-col bg-bg p-5 ${i === HELPS.length - 1 ? 'md:col-span-2 xl:col-span-2' : ''}`}
                >
                  <Icon size={18} className="text-dim" aria-hidden="true" />
                  <h3 className="mt-3 font-serif text-lg font-black">{h.title}</h3>
                  <p className="mt-2 flex-1 text-base leading-7 text-dim">{h.text}</p>
                  {h.to ? (
                    <Link className="mt-4 inline-flex items-center gap-1 text-base text-mineral hover:underline" to={h.to}>
                      {h.label} <ArrowRight size={13} />
                    </Link>
                  ) : (
                    <a
                      className="mt-4 inline-flex items-center gap-1 text-base text-mineral hover:underline"
                      href={h.href}
                      target="_blank"
                      rel="noreferrer"
                    >
                      {h.label} <ArrowRight size={13} />
                    </a>
                  )}
                </article>
              )
            })}
          </div>
        </Section>
      </div>

      <Drawer open={allRank} title={`贡献榜 · ${board.length} 人`} onClose={() => setAllRank(false)}>
        <SearchInput value={allQ} onChange={setAllQ} label="搜索贡献榜" placeholder="搜索 GitHub 用户名" className="mb-3" />
        {allHits.map((b) => (
          <LeaderRow
            key={b.user}
            entry={b}
            pioneer={pioneerByUser.get(term(b.user))}
            composition={compositionByUser.get(term(b.user))}
          />
        ))}
        {allHits.length === 0 && <p className="text-base text-dim">没有匹配的用户。</p>}
      </Drawer>

      <Drawer open={rulesOpen} title="计分规则" onClose={() => setRulesOpen(false)}>
        <ScoreRules />
      </Drawer>
    </div>
  )
}

function LeaderRow({
  entry,
  pioneer,
  composition,
}: {
  entry: LeaderboardEntry & { rank?: number }
  pioneer?: Badge
  composition?: Composition
}) {
  return (
    <div className="border-b border-line py-3">
      <div className="flex items-center gap-3">
        <span className="num w-8 shrink-0 text-right text-xs text-dim">{str(entry.rank)}</span>
        <Avatar user={entry.user} />
        <span className="flex min-w-0 flex-1 items-center gap-2">
          <Link
            className="min-w-0 truncate text-base hover:underline"
            title={'@' + entry.user}
            to={userPath(entry.user)}
          >
            @{entry.user}
          </Link>
          {pioneer && <PioneerBadge no={pioneer.no} />}
        </span>
        <span className="num shrink-0 text-base">
          {fmtInt(entry.points)}<span className="ml-0.5 text-xs text-dim">分</span>
        </span>
      </div>
      <ScoreBreakdown entry={entry} composition={composition} className="pl-11 sm:pl-[82px]" />
    </div>
  )
}

/** 计分规则面板：由贡献榜 Section actions 的「计分规则」按钮打开，内容在 Drawer 里。 */
function ScoreRules() {
  const bounty = BOUNTY_TIERS.map((t) => `≥${t.min} ×${t.mult}`).join('、')
  return (
    <div className="max-w-2xl">
      <p className="text-base leading-7 text-dim">
        总分只算按现在流程得的 Lean 分；确认问题、证明、形式化按篇/条计，知名论文乘赏金。审核、第二版、等价由审计台 AI 做，不再计分；证伪等旧分项也不再新增，历史明细仍保留在分数组成里。
      </p>
      <table className="mt-5 w-full table-fixed border-collapse text-xs">
        <colgroup>
          <col />
          <col className="w-24" />
          <col className="w-12" />
        </colgroup>
        <thead>
          <tr className="text-dim">
            <th className="border-b border-line py-2 pr-4 text-left font-normal">动作</th>
            <th className="border-b border-line py-2 pr-4 text-right font-normal">分值</th>
            <th className="border-b border-line py-2 text-right font-normal">单位</th>
          </tr>
        </thead>
        <tbody>
          {SCORE_RULES.map((r) => (
            <tr key={r.label}>
              <td className="border-b border-line py-2 pr-4">{r.label}</td>
              <td className="num border-b border-line py-2 pr-4 text-right whitespace-nowrap">{r.points}</td>
              <td className="border-b border-line py-2 text-right text-dim">{r.unit}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <p className="mt-4 text-xs leading-6 text-dim">
        赏金按论文引用数：{bounty}、其余 ×1，一篇论文的所有分都乘；笔误按十分之一。
      </p>
      <p className="mt-1 text-xs leading-6 text-dim">
        分数按 data/lean_credits.json 明细累加，逐项之和等于榜单总分。{AI4MATH_NOTE}
      </p>
    </div>
  )
}
