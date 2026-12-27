import { useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { useDefaultUser } from '../lib/useDefaultUser'
import { useData } from '../lib/useData'
import { relTime, str } from '../lib/format'
import { paperUrl, issueUrl, userPath } from '../lib/site'
import { paperRef, checkPaper, proposalTitle, recommendPrompt, recommendIssueUrl, STATUS_LABEL } from '../lib/recommend'
import CopyButton from './CopyButton'
import Tag from './Tag'
import ErrorBar from './ErrorBar'
import Skeleton from './Skeleton'

/** 推荐之后会怎样：第 1 步机器人当场做，第 2 步审计台 AI，通常一小时内。 */
const FLOW: Array<{ title: string; text: string }> = [
  { title: '机器人查一遍', text: '先查编号、重复推荐和 DeepMind 的形式化记录。没有 arXiv 版本的用 DOI，核实后先登记。标题、作者或公开全文有缺失时，系统会自动补查，拿到公开 PDF 后才送审。' },
  { title: '审计台 AI 判断', text: '读摘要，判断主要结论是不是严格推导出的数学结果、能不能忠实地写成 Lean 命题（物理、工程论文也可以，会注明 Lean 不核对的建模假设），列出要用的 Mathlib 定义，并在 Mathlib 源码里逐个核对。通常一小时内回复在 issue 里。' },
  { title: '进待领池', text: '能审计的放进待领池，网站上显示 AI 写的「要形式化的结论」和你的推荐理由。之后别人审完这篇，或找到实质性问题，你得 5 × 知名度倍数的推荐分（每篇一次）。' },
]

const CHECK_TEXT: Record<string, string> = {
  bad: '看不出 arXiv 编号或 DOI：写成 2501.01234、10.3390/photonics13010070，或粘贴 arXiv、doi.org 链接。',
  task: '这篇已经在论文池里了。让 AI 查一下谁在审、审到哪一步了。',
  audited: '这篇已经审过，结果在「论文」页。',
  waiting_metadata: '这个 DOI 已登记。系统会自动查标题、作者和公开全文，不用重复推荐。',
  waiting_pdf: '这篇已登记。系统会自动补取公开 PDF，拿到全文后再送审，不用重复推荐。',
  pending: '这篇已经有人推荐，正在等审计台 AI 判断。',
}

const FIELD = 'w-full border border-line bg-surface px-3 py-2.5 text-base text-ink outline-none transition-colors focus:border-dim'

/** 加入页里的「推荐一篇论文」（原推荐论文页）：表单、推荐之后会怎样、最近的推荐。 */
export default function RecommendSection() {
  const [opened, setOpened] = useState(false)
  const files = opened ? (['tasks', 'papers', 'proposals'] as const) : [] as const
  const { data, loading, error, retry } = useData(files, files)
  const [ref, setRef] = useState('')
  const [note, setNote] = useState('')

  const tasks = useMemo(() => data.tasks || [], [data.tasks])
  const papers = useMemo(() => data.papers || [], [data.papers])
  const proposals = useMemo(() => data.proposals || [], [data.proposals])
  const check = useMemo(() => checkPaper(ref, tasks, papers, proposals), [ref, tasks, papers, proposals])
  const recent = useMemo(() => [...proposals].reverse().slice(0, 10), [proposals])
  const loaded = !!(data.tasks && data.papers && data.proposals)
  const ready = loaded && (check.kind === 'ok' || check.kind === 'rejected')

  const me = useDefaultUser()
  const paperId = paperRef(ref)
  const lookup = loaded && !!paperId && !ready
  const prompt = check.kind === 'bad' || (paperId && !loaded) ? '' : recommendPrompt(paperId, note, lookup)
  const issue = ready && paperId ? new URL(recommendIssueUrl(paperId, note)) : null

  return (
    <section id="recommend" aria-labelledby="recommend-title">
      <div className="flex flex-wrap items-center justify-between gap-3">
        <h2 id="recommend-title" className="display min-w-0 text-2xl md:text-3xl">推荐一篇论文</h2>
        {prompt && <CopyButton text={prompt} label={lookup ? '复制查进度提示词' : '复制推荐提示词'} primary />}
      </div>
      <details className="recommend-options" onToggle={e => { if (e.currentTarget.open) setOpened(true) }}>
        <summary>指定论文、预览和推荐记录</summary>
        {opened && <>
          <div className="flex flex-wrap items-start justify-between gap-3">
            <p className="max-w-3xl leading-7 text-dim">
              填上编号，顶部的提示词就只推荐这一篇。留空让 AI 找一篇。AI 会先查重，再用你的 GitHub 账号公开推荐。
            </p>
            <Link className="link-quiet text-sm" to={(me ? userPath(me) + '&' : '/user?') + 'view=recommended'}>
              查看我的推荐和进度 →
            </Link>
          </div>
          {error && <ErrorBar onRetry={retry} />}
          <div className="recommend-grid mt-6" aria-busy={!loaded}>
            <div className="recommend-entry">
              <form
                className="max-w-2xl space-y-5"
                onSubmit={(e) => {
                  e.preventDefault()
                  if (issue) window.open(issue.href, '_blank', 'noreferrer')
                }}
              >
                <label className="block">
                  <span className="mb-2 block text-sm text-dim">arXiv 编号、DOI 或链接</span>
                  <input
                    className={FIELD + ' num'}
                    value={ref}
                    onChange={(e) => setRef(e.target.value)}
                    placeholder="2501.01234、10.3390/… 或链接"
                    autoComplete="off"
                    spellCheck={false}
                    aria-describedby="check-msg"
                    aria-invalid={check.kind === 'bad'}
                    data-ready={!!issue}
                  />
                </label>
                <p id="check-msg" className="min-h-6 text-sm leading-6" aria-live="polite">
                  {!loaded ? (
                    <span className="text-dim">{error ? '未能加载全部记录，请重试。' : '正在核对已有记录…'}</span>
                  ) : check.kind === 'ok' ? (
                    <span className="text-mineral">
                      <a className="link-quiet" href={paperUrl(check.id)} target="_blank" rel="noreferrer">{check.id}</a>{' '}
                      还没人审过，可以推荐。
                    </span>
                  ) : check.kind === 'rejected' ? (
                    <span className="text-amber">
                      以前被判暂不收：{check.why || '写不出忠实的 Lean 命题'}。补充说明哪条结论能写成 Lean，可以再推荐一次。
                    </span>
                  ) : check.kind === 'waiting_pdf' || check.kind === 'waiting_metadata' ? (
                    <span className="text-amber">{CHECK_TEXT[check.kind]}</span>
                  ) : check.kind !== 'empty' ? (
                    <span className="text-vermilion">{CHECK_TEXT[check.kind]}</span>
                  ) : <span className="text-dim">支持 arXiv 摘要页、PDF 链接和 doi.org 链接，自动去掉版本号。</span>}
                </p>

                <label className="block">
                  <span className="note-label mb-2 text-sm text-dim">
                    哪条结论值得查（选填）
                    <span className="note-count" aria-hidden="true" data-limit={note.length === 500}>{note.length} / 500</span>
                  </span>
                  <textarea
                    className={FIELD + ' min-h-20 leading-7'}
                    value={note}
                    maxLength={500}
                    onChange={(e) => setNote(e.target.value)}
                    placeholder="例如：Theorem 3 的计数公式在小参数下可以直接验算"
                  />
                </label>
                <div className="flex flex-wrap items-center gap-3">
                  <button
                    type="submit"
                    disabled={!issue}
                    className="border border-line px-4 py-2.5 text-sm hover:border-dim disabled:cursor-not-allowed disabled:opacity-40"
                  >
                    自己去 GitHub 提交
                  </button>
                </div>
                <p className="text-sm leading-6 text-dim">
                  {lookup ? '已经有记录，提示词只让 AI 查询进度。' : '复制后不会自动发布。每人每天最多推荐 100 篇，仓库所有者除外。'}
                </p>
              </form>
              <details className="mt-8 max-w-3xl border border-line bg-surface">
                <summary className="cursor-pointer list-none px-4 py-2.5 text-xs text-dim transition-colors hover:bg-surface-2 hover:text-ink">
                  推荐之后会怎样
                </summary>
                <ol className="list-decimal space-y-4 px-4 py-3 pl-10 text-sm leading-7 marker:font-mono marker:text-dim">
                  {FLOW.map((s) => (
                    <li key={s.title} className="pl-1">
                      <b className="font-semibold text-ink">{s.title}</b>
                      <span className="block text-dim">{s.text}</span>
                    </li>
                  ))}
                </ol>
                {prompt && <>
                  <p className="px-4 pb-2 text-xs text-dim">给 AI 的提示词全文</p>
                  <pre className="prompt-box m-4 mt-0" tabIndex={0}>{prompt}</pre>
                </>}
              </details>
            </div>
            <div className="recommend-recent">
              <section className="issue-preview" aria-labelledby="issue-preview-title">
                <div className="issue-heading">
                  <h3 id="issue-preview-title">推荐预览</h3>
                  <span key={check.kind} data-ready={!!issue}>{!ref.trim() ? '待填写' : !loaded ? '核对中' : issue ? '可提交' : check.kind === 'bad' ? '检查编号' : '已有记录'}</span>
                </div>
                <div className="issue-draft">
                  <div>
                    <span>公开标题</span>
                    {issue ? <code>{issue.searchParams.get('title')}</code> :
                      <p>{!loaded ? '正在核对已有记录…' : paperId ? paperId + ' 已有记录，暂不生成推荐。' : '填写有效编号后自动生成'}</p>}
                  </div>
                  <div>
                    <span>正文</span>
                    {note.trim() ? <p className="issue-text">{note.trim()}</p> :
                      <p>可以写下定理编号、适用条件，或一组便于验证的参数。</p>}
                  </div>
                </div>
                <p>选择手动提交时，会先打开 GitHub 草稿。</p>
              </section>
              <h3 className="mb-4 text-base font-semibold">最近的推荐</h3>
              {(!loaded && !error) || (loading && !data.proposals) ? (
                <Skeleton rows={4} />
              ) : error && !data.proposals ? null : recent.length ? (
                <ul className="divide-y divide-line border-y border-line">
                  {recent.map((p, i) => {
                    const st = STATUS_LABEL[str(p.status)] || { label: str(p.status), tone: 'neutral' as const }
                    return (
                      <li key={p.id + i} className="grid gap-2 py-4 md:grid-cols-[9rem_1fr_auto] md:items-baseline md:gap-6">
                        <Tag tag={st} className="justify-self-start" />
                        <div className="min-w-0">
                          <a className="link-quiet text-base text-ink [overflow-wrap:anywhere]" href={paperUrl(p.id)} target="_blank" rel="noreferrer">
                            <span className="num text-dim">{p.id}</span> {proposalTitle(p)}
                          </a>
                          {(p.claim || p.why) && (
                            <p className="mt-1 text-sm leading-6 text-dim">{p.status === 'accepted' ? p.claim : p.why}</p>
                          )}
                        </div>
                        <div className="text-xs text-dim md:text-right">
                          {p.user && <Link className="link-quiet" to={userPath(str(p.user))}>{p.user}</Link>}
                          {' · '}
                          {p.issue ? (
                            <a className="link-quiet" href={issueUrl(p.issue)} target="_blank" rel="noreferrer">
                              {relTime(p.decided_at || p.at)}
                            </a>
                          ) : relTime(p.decided_at || p.at)}
                        </div>
                      </li>
                    )
                  })}
                </ul>
              ) : (
                <p className="text-sm text-dim">还没有新的推荐。</p>
              )}
            </div>
          </div>
        </>}
      </details>
    </section>
  )
}
