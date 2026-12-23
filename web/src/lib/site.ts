import { bountyOf } from './format'

export const REPO = 'lizaixi01/paper-audit-desk'
export const SITE = `https://${REPO.split('/')[0]}.github.io/${REPO.split('/')[1]}`
export const NEW_ISSUE = `https://github.com/${REPO}/issues/new`
export const GITHUB = `https://github.com/${REPO}`
export const AUDIT_STANDARD = `https://github.com/${REPO}/blob/main/AUDIT_STANDARD.md`
export const LEAN_PROCESS = `https://github.com/${REPO}/blob/main/docs/LEAN_PROCESS.md`
export const PARTICIPANT_MCP = `${GITHUB}/blob/main/docs/PARTICIPANT_MCP.md`

export const helpIssueUrl = (title: string, body: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body)

export const newIssueUrl = (title: string, body: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body)

export const disputeUrl = (): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent('[异议] ') +
  '&body=' + encodeURIComponent('对哪一条（论文编号 + 结论编号）有异议，理由和依据：\n\n')

export const issueUrl = (issue: number | string): string =>
  `https://github.com/${REPO}/issues/${encodeURIComponent(String(issue))}`

/** 论文编号是 DOI（doi:10.xxxx/…，没有 arXiv 版本的论文，docs/DOI_PAPERS.md）。 */
export const isDoi = (id: string): boolean => id.startsWith('doi:')

/** 原文链接：arXiv 论文链到 abs 页，DOI 论文链到 doi.org。
 *  编号可能带斜杠（旧式 math/0301343、DOI）：只编码各段，斜杠要保留，否则链接会变成 math%2F0301343。 */
export const paperUrl = (id: string): string => {
  const path = (x: string) => x.split('/').map(encodeURIComponent).join('/')
  return isDoi(id) ? `https://doi.org/${path(id.slice(4))}` : `https://arxiv.org/abs/${path(id)}`
}

/** 原文在哪：「arXiv」或「出版方」（DOI 论文）。 */
export const paperSource = (id: string): string => (isDoi(id) ? '出版方' : 'arXiv')

/** 站内个人页：贡献榜、领取记录、赏金榜的名字都指向这里。 */
export const userPath = (user: string): string => '/user?u=' + encodeURIComponent(user)

/** 论文编号放进 shell 命令：DOI 可能带括号（10.1016/0022-247x(65)90049-1），要加单引号。和 tools/ci.py 的 sh 一致。 */
export const shellArg = (x: string): string => (/^[A-Za-z0-9_./:@%+=,-]+$/.test(x) ? x : "'" + x.replace(/'/g, "'\\''") + "'")

export const claimPrompt = (id: string, title: string, citations: number, dirName: string, landmark = false): string => {
  const bounty = bountyOf(citations, landmark)
  const meta = ['引用 ' + citations, bounty > 1 ? '赏金 ×' + bounty : '', dirName].filter(Boolean).join(' · ')
  return [
    '只审我选的这篇论文，不能领取就告诉我，别换题。',
    '论文：' + id + ' 《' + (title || '（标题待补）') + '》',
    '原文：' + paperUrl(id),
    meta,
    '',
    '已接 paper-audit-desk MCP 时，调用 next_task(' + JSON.stringify({ paper: id }) + ')。先按条复核，交完盲写再看这一条的原版、证等价。每次做完先查复核队列，空了再领论文。每步提交前跑 lean_check，并按 ' + SITE + '/prompt/pcc-audit-zh.md 另开无记忆独立子 Agent 完成 PCC v5.1 隔离审计（所有修补须写 -- [REPAIR] 注释并附 pcc_cert；证伪须两次独立复核并用纯 Python 按原文重算反例），通过后再 submit，等回执不要重交。',
    '未接 MCP 时按 ' + SITE + '/join-zh.txt 准备 desk.py，使用以下命令。',
    '1. 运行 python3 desk.py claim ' + shellArg(id) + ' --wait --json。收到 review_required 先按 review 做完复核，再用 resume 重试。确认领到才用 python3 desk.py prompt ' + shellArg(id) + ' 查看要求。',
    '2. 先交陈述。每条主结论写成 def claim_k : Prop（写不出的在 skipped 说明原因），所有实质性修补须在 Lean 用 -- [REPAIR] 注释并附 pcc_cert / cert.json。先跑 python3 desk.py lean-check formalise meta.json claims.lean --cert cert.json --tex paper.tex --pcc-strict --json 并按 ' + SITE + '/prompt/pcc-audit-zh.md 由无记忆独立子 Agent 审计通过，再用 python3 desk.py formalise ' + shellArg(id) + ' meta.json claims.lean --wait --json 提交。',
    '3. 用 python3 desk.py mine --json 查进度。第二版交齐后，审计台 AI 就能核对两版和原文。两版审核通过且 Lean 证出等价才冻结。',
    '4. 冻结后在 proofs.lean 中写出 prove_claim_k 或 refute_claim_k 并过一轮独立子 Agent PCC 审计（若含 refute_claim_k 须两次独立复核并用纯 Python 按论文原文定义重算反例），通过后用 python3 desk.py solve A<n> proofs.lean --wait --json 批量提交。确实做不出来的用 python3 desk.py stuck A<n>.claim_k "<卡在哪>" --wait --json 说明。',
  ].filter((x) => x !== undefined).join('\n')
}

