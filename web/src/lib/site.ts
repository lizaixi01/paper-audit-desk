export const REPO = 'lizaixi01/paper-audit-desk'
export const SITE = `https://${REPO.split('/')[0]}.github.io/${REPO.split('/')[1]}`
export const NEW_ISSUE = `https://github.com/${REPO}/issues/new`
export const GITHUB = `https://github.com/${REPO}`
export const AUDIT_STANDARD = `https://github.com/${REPO}/blob/main/AUDIT_STANDARD.md`
export const LEAN_PROCESS = `https://github.com/${REPO}/blob/main/docs/LEAN_PROCESS.md`

export const addIssueUrl = (): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent('add ') +
  '&body=' + encodeURIComponent('标题里 add 后面写 arXiv 编号（例如 add 2501.01234），这里写一句为什么值得审（可以不写）：\n\n')

export const helpIssueUrl = (title: string, body: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body)

export const newIssueUrl = (title: string, body: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body)

export const disputeUrl = (): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent('[异议] ') +
  '&body=' + encodeURIComponent('对哪一条（论文编号 + 结论编号）有异议，理由和依据：\n\n')

export const issueUrl = (issue: number | string): string =>
  `https://github.com/${REPO}/issues/${encodeURIComponent(String(issue))}`

export const arxivUrl = (id: string): string => `https://arxiv.org/abs/${encodeURIComponent(id)}`

/** 站内个人页：贡献榜、领取记录、赏金榜的名字都指向这里。 */
export const userPath = (user: string): string => '/user?u=' + encodeURIComponent(user)

export const claimPrompt = (id: string, title: string, citations: number, dirName: string): string => {
  const bounty = citations >= 100 ? 3 : citations >= 50 ? 2 : 1
  const meta = ['引用 ' + citations, bounty > 1 ? '赏金 ×' + bounty : '', dirName].filter(Boolean).join(' · ')
  return [
    '我要把这篇论文的结论形式化成 Lean 命题，交给论文审计台。',
    '论文：' + id + ' 《' + (title || '（标题待补）') + '》',
    '原文：https://arxiv.org/abs/' + id,
    meta,
    '',
    '请按 ' + SITE + '/join-zh.txt 的说明做，避免和别人撞车：',
    '1. 准备：curl -O ' + SITE + '/tools/desk.py（当前目录已有就跳过），并确认 gh auth status 已登录。',
    '2. 领取：python3 desk.py claim ' + id + '。',
    '3. 形式化：照 ' + SITE + '/prompt/lean-zh.md 把它最新 arXiv 版本的结论忠实地写成 Lean 命题——每条结论一个 def claim_k : Prop，只写命题不写证明；没有把握的结论放进 skipped，不要写弱化、空洞或换了意思的命题。',
    '4. 提交：先 python3 desk.py lean-check formalise meta.json claims.lean 跑一遍和 CI 一样的检查（在仓库 clone 里运行才会编译），通过后 python3 desk.py formalise ' + id + ' meta.json claims.lean --wait。',
    '5. 查结果：--wait 最后一行是 JSON，status 为 ok 时 id 就是编号 A<n>；之后随时可以 python3 desk.py status <issue 号> 复查。正文放不下时把 .json 和 Lean 文件改名成 .txt 拖进 issue 作附件（GitHub 不收 .lean）。',
  ].filter((x) => x !== undefined).join('\n')
}

