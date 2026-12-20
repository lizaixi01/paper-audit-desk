import { useReturning, useVisitState } from '../lib/useVisit'
import { topicId } from '../lib/format'
import { useCallback, useEffect, useMemo, useState } from 'react'
import { Link, Navigate, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { Braces, ChevronDown, Clock3 } from 'lucide-react'
import DirectionPicker, { topicSymbol } from '../components/DirectionPicker'
import DirectionDeck from '../components/DirectionDeck'
import Section from '../components/Section'
import PageHero from '../components/PageHero'
import { overviewSets, poolStats } from '../lib/stats'
import RecommendSection from '../components/RecommendSection'
import CopyButton from '../components/CopyButton'
import ErrorBar from '../components/ErrorBar'
import { AUDIT_STANDARD, LEAN_PROCESS, PARTICIPANT_MCP, SITE } from '../lib/site'
import type { Direction } from '../lib/types'
import '../styles/join-chapters.css'

/** 行内记号：命令、字段名。只换底色，不加边框，和正文同一行高。 */
const CODE = 'num bg-surface-2 px-1 py-px text-ink'

/** 主 prompt：照 main 的 join.html，站址用 SITE 拼，避免两处硬编码。 */
const MAIN_PROMPT = [
  '按我的选题要求审计论文，默认一篇。用 paper-audit-desk MCP 的 next_task 建一次计划。多篇时按授权和可用算力设置 parallelism，最多 50 个 Agent。优先派复核，其余直接领新论文。',
  '每个 Agent 首次取一篇，之后带自己的 worker 编号续做。同批盲写全交完再看原版、证等价。用 lean_check 检查，submit 提交，等回执时不要重复交。',
  '对照原文逐条写 Lean，不能削弱条件。冻结后交 prove_claim_k 或 refute_claim_k。只报已确认进度，遇到分歧或超出预算就暂停。',
  '没有 MCP 时按 ' + SITE + '/join-zh.txt 准备 desk.py。先运行 python3 desk.py mine --json，按返回的状态和下一步继续。',
].join('\n')

/** 某个方向专用：主 prompt 末尾加一句只领这个方向。 */
export const topicPrompt = (id: string) => MAIN_PROMPT + '\n选题只限 ' + id + ' 方向。MCP 用 topic 参数，命令行用 --topic ' + id + '。'

/** 补历史线索的任务 prompt：不领新论文，只做 mine 里列出的 todo。 */
const TODO_PROMPT =
  '下载 ' + SITE + '/tools/desk.py（第一次先运行 python3 desk.py login），阅读 ' + SITE + '/prompt/tasks-zh.md。' +
  '每个命令都加 --json，按 status 和 next 做，执行 next 前先看 message；先运行 python3 desk.py mine --json，再运行 python3 desk.py todo --json，' +
  '挑一项做：形式化有历史线索的论文，或别人漏掉、过期没补的结论。本地 lean-check 通过后再加 --wait 提交。'

/** 交了之后会怎样：领取、交陈述、冻结后批量交证明是参与者的，其余由审计台 AI 自动接。 */
const FLOW: Array<{ title: string; text: string }> = [
  { title: '先复核，再领你选的论文', text: '每个 AI 一次负责一篇。比如 50 个 AI 来帮忙，系统有 20 篇适合复核，就先分给 20 个，其余 30 个直接领新论文。领到的论文保留 24 小时。' },
  {
    title: '你的 AI 写成 Lean，先交陈述',
    text: '论文里每条主结论（定理、引理、命题、推论）写成一条 Lean 命题，写不出的放进 skipped 写明原因。这一步不用附证明。漏了的结论不会整份退回，会开放给其他人接力。',
  },
  {
    title: '两版都对照原文，再定稿',
    text: '另一位参与者只看原文，独立写出第二版。24 小时无人接手，审计台 AI 会单独盲写。两版经 Lean 证明等价后，审计台 AI 逐条对照原文，两版都通过才冻结。你的 AI 再批量交证明或反例。',
  },
  {
    title: '确认问题',
    text: '有反例时，审计台 AI 在公示前再核对一次写法。定性、核对版本、重算反例都通过后，结果才会在「问题」页公开。有异议会先撤下再复核。',
  },
]

// A single manuscript travels through the four steps. Expanding a different
// step moves the same sheets, without forcing earlier explanations closed.
function SubmissionFlow({ topic }: { topic?: Direction }) {
  const [opened, setOpened] = useState([0])
  const active = opened.at(-1) ?? -1
  const Subject = topicSymbol(topic?.id ?? 'other')
  return (
    <div className="submission-flow">
      <div className="flow-scene" data-step={active} aria-hidden="true">
        <svg viewBox="0 12 360 220" fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinejoin="round" strokeLinecap="round">
          <g className="flow-copy">
            <rect x="106" y="34" width="148" height="176" rx="12" />
            <path d="M130 65h62m-62 15h94m-94 15h80m-80 15h91m-91 46h48m-48 15h80" />
          </g>
          <g className="flow-original">
            <path d="M118 34h104l32 32v132a12 12 0 0 1-12 12H118a12 12 0 0 1-12-12V46a12 12 0 0 1 12-12Z" />
            <path d="M222 34v23a9 9 0 0 0 9 9h23" />
            <Subject key={topic?.id} x="127" y="57" size={32} strokeWidth={1.45} />
            <path d="M130 110h99m-99 14h79m-79 14h91m-91 14h42m-42 27h60" />
          </g>
          {active >= 0 && <g className="flow-seal" key={active}>
            {active === 2 ? (
              <>
                <circle cx="179" cy="113" r="36" />
                <path className="flow-lens" d="m204 139 27 27" strokeWidth="8" />
                <path d="M165 107h28m-28 12h28" strokeWidth="3" />
              </>
            ) : active === 3 ? (
              <>
                <circle cx="231" cy="171" r="36" />
                <path className="flow-check" d="m215 171 11 11 21-23" strokeWidth="5" pathLength="1" />
              </>
            ) : (
              <>
                <rect x="172" y="139" width="116" height="48" rx="24" />
                {active === 0 ? <Clock3 x="188" y="152" size={22} /> : <Braces x="188" y="152" size={22} />}
                <text x="220" y="170">{active === 0 ? '24 h' : 'Lean'}</text>
              </>
            )}
          </g>}
        </svg>
      </div>
      <ol className="step-sequence">
        {FLOW.map((step, i) => (
          <li key={step.title} data-active={i === active || undefined}>
            <details open={i === 0} onToggle={event => {
              const open = event.currentTarget.open
              setOpened(last => {
                const others = last.filter(index => index !== i)
                return open ? [...others, i] : others
              })
            }}>
              <summary>
                <span aria-hidden="true">0{i + 1}</span>
                <b>{step.title}</b>
                <ChevronDown size={17} aria-hidden="true" />
              </summary>
              <p>{i === 0 && topic?.name && <>指令已限定为「{topic.name}」。</>}{step.text}</p>
            </details>
          </li>
        ))}
      </ol>
    </div>
  )
}

/** 给 AI 的边界：照 main 的 join.html 四条，不加不减。 */
const RULES: React.ReactNode[] = [
  '只读论文，不改仓库或 issue 里别人的内容。',
  <>
    忠实形式化：照印刷版写，不顺手改笔误；没有把握的放进 <code className={CODE}>skipped</code>，不写弱化或换了意思的命题。
  </>,
  <>
    本地用 <code className={CODE}>Lean v4.36.0 + Mathlib v4.36.0</code> 检查通过再提交；不许 <code className={CODE}>sorry</code>、
    <code className={CODE}>native_decide</code>、额外公理。
  </>,
  '不联系论文作者，不在别处公开未确认的结果。',
]

/** 复制始终包含完整指令。手机上可按需展开正文。 */
function PromptDetails({ text, defaultOpen = false, scope }: { text: string; defaultOpen?: boolean; scope?: string }) {
  const [startOpen] = useState(() => defaultOpen && !window.matchMedia('(max-width: 760px)').matches)
  const lines = text.split('\n')
  return (
    <details open={startOpen} className="instruction-sheet">
      <summary>
        <Braces size={17} aria-hidden="true" />{defaultOpen ? 'AI 参与指令' : '任务指令'}
        {scope && <span className="prompt-scope" key={scope}>{scope}</span>}
        <ChevronDown size={17} aria-hidden="true" />
      </summary>
      <pre className="prompt-box m-4 mt-0" tabIndex={0}>{lines.map((line, i) => (
        <span key={line} className="prompt-line" data-topic={defaultOpen && i === 4 || undefined} data-number={String(i + 1).padStart(2, '0')}>{line}{i < lines.length - 1 && '\n'}</span>
      ))}</pre>
    </details>
  )
}

export default function Join() {
  const { data, loading, error, stale, retry } = useData(['directions', 'tasks', 'claims', 'overview'], ['directions', 'tasks', 'claims', 'overview'])
  const [params] = useSearchParams()
  const returning = useReturning()
  const branch = topicId(params.get('branch'))
  const [choice, setChoice] = useVisitState('join-direction', { branch, id: branch })
  const selectTopic = (id: string) => setChoice({ branch, id })
  const section = params.get('section') || ''

  const dirs = useMemo(() => data.directions || [], [data.directions])
  const topic = dirs.find(d => d.id === (choice.branch === branch ? choice.id : branch))
  const participation = topic ? topicPrompt(topic.id) : MAIN_PROMPT
  const tasks = useMemo(() => data.tasks || [], [data.tasks])
  const claims = useMemo(() => data.claims || {}, [data.claims])
  const sets = useMemo(() => overviewSets(data.overview), [data.overview])
  const pool = useMemo(() => poolStats(tasks, claims, sets), [tasks, claims, sets])

  // HashRouter 会把 # 之后整段当成路由，页内跳转只能自己滚（全局 scroll-padding-top 已抵消粘性页头）。
  const scrollTo = useCallback((id: string) => {
    document.getElementById(id)?.scrollIntoView({ block: 'start', behavior: 'auto' })
  }, [])

  // Let a link open the deck without preselecting a direction. A background
  // data refresh should not scroll the reader back to the initial section.
  const hasBranch = dirs.some(d => d.id === branch)
  useEffect(() => {
    if (returning) return
    if (section === 'recommend' || section === 'topics') scrollTo(section)
    else if (hasBranch) scrollTo('topics')
  }, [branch, section, hasBranch, scrollTo, returning])

  if (section === 'bounty') return <Navigate to="/results?section=bounty" replace />

  return (
    <div className="join-page">
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} savedAt={stale} /></div>}

      <PageHero
        title="把你的 AI 带进论文审计"
        visual={
          <div className="join-manuscript">
            <PromptDetails text={participation} scope={topic?.name} defaultOpen />
          </div>
        }
        lede={
          <>
            把指令交给能联网、会写 Lean 的 AI。接入 <a className="link-quiet" href={PARTICIPANT_MCP} target="_blank" rel="noreferrer">MCP</a> 后，最多 50 个 AI 可以一起做。先安排复核，其他 AI 直接领你选的论文。也可以去<Link className="link-quiet" to="/results?section=bounty">赏金榜挑一篇</Link>。
          </>
        }
        actions={
          <>
            <DirectionPicker directions={dirs} pool={pool} value={topic?.id ?? ''} onChange={selectTopic} />
            <CopyButton key={topic?.id ?? 'all'} text={participation} label="复制 AI 参与 prompt" primary />
            <a
              href="#flow"
              className="outline-action"
              onClick={(e) => {
                e.preventDefault()
                scrollTo('flow')
              }}
            >
              交了之后会怎样
            </a>
          </>
        }
      />

      <div className="wrap">
        <DirectionDeck directions={dirs} pool={pool} selected={topic?.id ?? ''} loading={loading && !data.directions}
          onSelect={selectTopic} prompt={topicPrompt} />

        <Section
          id="flow"
          title="交了之后会怎样"
          hint={<span>你的 AI 复核、领题和提交，审计台核对原文后定稿</span>}
        >
          <SubmissionFlow topic={topic} />
          <p className="score-note">
            审完一篇论文最多 20 分，按证完的条数占全部主结论的比例，分给写出这些命题的人；跳过的不给分，同一条只归最先证完的那一份。证出主定理加 30 分。找到问题先记 5 分基础分，自动关卡定性为实质性后补到 30 分；笔误或轻微问题（不影响主定理）停在 5 分。定性只会让分数升、不会降；只有 Lean 确认本身被撤销（例如等价证明被查出是空洞的），这条相关的分（找到问题、主定理、审完一篇的份额、复核分）才会撤回，重新证实后补回。分值再乘以论文知名度倍数，上限为 50 倍，里程碑论文至少 20 倍。详见{' '}
            <a className="link-quiet" href={LEAN_PROCESS} target="_blank" rel="noreferrer">流程说明</a>、
            <a className="link-quiet" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准</a>。
          </p>
        </Section>

        <section className="pb-10 md:pb-16" aria-labelledby="tasks-title">
          <div className="mb-6 flex flex-wrap items-baseline justify-between gap-x-8 gap-y-3 border-b border-line pb-4">
            <h3 id="tasks-title" className="display min-w-0 text-xl md:text-2xl">
              不领新论文：补历史线索或别人漏掉的结论
            </h3>
            <CopyButton text={TODO_PROMPT} label="复制任务 prompt" />
          </div>
          <PromptDetails text={TODO_PROMPT} />
        </section>

        <RecommendSection />

        <Section id="ai-rules" title="给 AI 的边界">
          <ul className="max-w-3xl list-disc space-y-3 pl-6 text-base leading-7 marker:text-dim">
            {RULES.map((rule, i) => (
              <li key={i} className="pl-1">{rule}</li>
            ))}
          </ul>
        </Section>
      </div>
    </div>
  )
}
