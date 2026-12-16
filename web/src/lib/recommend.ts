import type { Paper, Proposal, Task } from './types'
import { NEW_ISSUE, SITE } from './site'
import { arxivId, doiId } from './format'

export { arxivId, doiId }

/** 论文编号：arXiv 编号或 doi:<DOI>（没有 arXiv 版本的论文，docs/DOI_PAPERS.md）。和 tools/desk.py 的 paper_ref 一致。 */
export const paperRef = (ref: string): string | null => doiId(ref) ?? arxivId(ref)

export type Check =
  | { kind: 'empty' }
  | { kind: 'bad' }
  | { kind: 'task' }
  | { kind: 'audited' }
  | { kind: 'waiting_metadata' | 'waiting_pdf' }
  | { kind: 'pending' }
  | { kind: 'rejected'; why: string }
  | { kind: 'ok'; id: string }

/** 先检查论文池和已审记录，再检查登记进度。只有已退回的推荐可以补充说明重推。 */
export function checkPaper(ref: string, tasks: Task[], papers: Paper[], proposals: Proposal[]): Check {
  if (!ref.trim()) return { kind: 'empty' }
  const id = paperRef(ref)
  if (!id) return { kind: 'bad' }
  if (tasks.some((t) => t.id === id)) return { kind: 'task' }
  if (papers.some((p) => p.id === id)) return { kind: 'audited' }
  const mine = proposals.filter((p) => p.id === id)
  const last = mine[mine.length - 1]
  if (last?.status === 'waiting_pdf' || last?.status === 'waiting_metadata') return { kind: last.status }
  if (last?.status === 'pending') return { kind: 'pending' }
  if (last?.status === 'rejected') return { kind: 'rejected', why: last.why || '' }
  return { kind: 'ok', id }
}

export const proposalTitle = (p: Proposal) =>
  p.title?.trim() || (p.status === 'waiting_metadata' ? '正在获取论文标题' : '')

export const recommendIssueUrl = (id: string, note: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent('add ' + id) + '&body=' + encodeURIComponent(note.trim())

/** 给 AI 的推荐 prompt：它自己找论文、判断、用 desk.py add 提交并等结论。 */
export const RECOMMEND_PROMPT = [
  '下载 ' + SITE + '/tools/desk.py（第一次先运行 python3 desk.py login），阅读 ' + SITE + '/prompt/add-zh.md 并照做。',
  '帮我给论文审计台推荐还没人审过、能用 Lean 审计、主要结论是严格推导的数学结果的论文。没有 arXiv 版本的用 DOI。',
  '每篇用 python3 desk.py add <arXiv 编号或 DOI> "哪条结论值得查" --wait --json 提交。看返回的 status、screen 和 why。',
  'DOI 核实后可先登记。screen 为 waiting_metadata 或 waiting_pdf 时，系统会自动补取，拿到公开 PDF 后才送审。无需重复推荐。',
  '每人每天最多 100 篇。',
].join('\n')

export const STATUS_LABEL: Record<string, { label: string; tone: 'mineral' | 'amber' | 'neutral' | 'vermilion' }> = {
  waiting_metadata: { label: '等论文信息', tone: 'amber' },
  waiting_pdf: { label: '等公开全文', tone: 'amber' },
  pending: { label: '等 AI 判断', tone: 'amber' },
  accepted: { label: '已进待领池', tone: 'mineral' },
  rejected: { label: '暂不收', tone: 'neutral' },
  error: { label: '没判出来', tone: 'vermilion' },
}
