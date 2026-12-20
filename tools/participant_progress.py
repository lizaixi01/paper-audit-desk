"""参与者的推荐与进度。只读查询不调用 desk.mine，避免顺手关闭 GitHub issue。"""
from contextlib import closing
import sqlite3
import time

import desk


def audit_counts(credits):
    """每行审计分已带全篇进度。同一篇只取一次，不累计。"""
    return {c['paper']: dict(finished=c['finished'], total=c['total'], complete=bool(c.get('complete') and c['finished'] == c['total']))
            for c in credits if c.get('kind') == 'audit' and c.get('source') != 'AI4math'
            and c.get('paper') and c.get('total') and c.get('finished') is not None and 0 <= c['finished'] <= c['total']}


def my_progress(index, read, user, *, paper=None, offset=0, limit=10):
    """按当前身份看自己，沿用 mine 的下一步和网页逐篇计数。每组独立计数、同步翻页。"""
    if type(offset) is not int or offset < 0 or type(limit) is not int or not 1 <= limit <= 50:
        raise ValueError('offset 从 0 开始，limit 为 1～50。')
    pid = desk.paper_ref(paper) if paper else None
    if paper and not pid:
        raise ValueError('请填 arXiv 编号、DOI 或论文链接。')
    lean, leases, credits = index['lean'], index['leases'], index['credits']
    todo, waiting, _ = desk.mine_rows(lean, leases, user)
    duties = desk.duty_rows(lean, index['duties'], user)
    me = read('progress.json')['users'].get(user.lower(), {})
    counts = audit_counts(credits)
    papers = []
    for p in me.get('papers', []):
        row = {k: p[k] for k in ('paper', 'title', 'act', 'claimed', 'missing', 'todo', 'wait', 'done') if k in p}
        if p['paper'] in counts:
            row['audit'] = counts[p['paper']]
        papers.append(row)
    # 旧数据只有推荐分。按篇保留最新回执，和用户页一样。
    recent = {}
    for r in desk.recommended_rows(read('proposals.json'), credits, user):
        key = r['paper']
        if key in recent and not r.get('issue') and 'title' not in r:
            recent[key]['points'] = r['points']
            continue
        recent.pop(key, None)
        if r['status'] == 'accepted':
            r['lease'] = leases.get(key, {}).get('status')
            if key in counts:
                r['audit'] = counts[key]
        recent[key] = r
    recommended = sorted(recent.values(), key=lambda r: r.get('issue') or 0, reverse=True)
    groups = dict(todo=duties + todo, waiting=waiting, papers=papers, recommended=recommended)
    if pid:
        groups = {k: [r for r in rows if r.get('paper') == pid] for k, rows in groups.items()}
    totals = {k: len(rows) for k, rows in groups.items()}
    # 网页待办按「复核条数 + 有待办的论文篇数」显示。todo 本身保留可逐条执行的所有步骤。
    overview = dict(assigned_reviews=sum(1 for r in duties if not pid or r['paper'] == pid),
                    todo_papers=0, waiting_papers=0, ended_papers=0, recommended=totals['recommended'])
    for p in groups['papers']:
        if p.get('act'):
            overview['todo_papers'] += 1
        elif p.get('wait'):
            overview['waiting_papers'] += 1
        elif p.get('done'):
            overview['ended_papers'] += 1
    page = {k: rows[offset:offset + limit] for k, rows in groups.items()}
    first = next(iter(page['todo']), {})
    return dict(status='ok', user=user, totals=totals, overview=overview, **page,
                next_offset=offset + limit if offset + limit < max(totals.values()) else None,
                next=first.get('next', ''), message=first.get('message') or
                ('本页没有待办。' if totals['todo'] else '没有需要处理的待办。'))


def recommend_paper(index, read, user, root, *, paper, note='', preview=True):
    """同机同账号多个 Agent 同时推荐，只开一个 issue。预览不写记录。"""
    pid = desk.paper_ref(paper)
    if not pid or len(pid) > 240:
        raise ValueError('请填有效的 arXiv 编号、DOI 或论文链接。')
    if not isinstance(note, str) or len(note) > 500 or type(preview) is not bool:
        raise ValueError('推荐理由限 500 字，preview 必须是布尔值。')
    blocked = desk.add_blocker(pid, read)
    if not blocked and any(r.get('paper') == pid for r in read('submissions.json')):
        blocked = dict(status='rejected', reason='audited', paper=pid, next='', message='这篇已有审计记录。')
    counts = audit_counts(index['credits'])
    if blocked:
        key = blocked['paper']
        if key in counts:
            blocked['audit'] = counts[key]
        blocked['lease'] = index['leases'].get(key, {}).get('status')
        return blocked
    prior = next((p for p in reversed(read('proposals.json')) if p['id'] == pid), None)
    if prior and prior.get('status') == 'rejected' and (not note.strip() or note.strip() == prior.get('note')):
        return dict(status='blocked', reason='rejected', paper=pid, why=prior.get('why', ''),
                    message='上次未通过。补充说明哪条结论能写成 Lean 后再推荐。', next='recommend_paper')
    if preview:
        return dict(status='ready', user=user, paper=pid, note=note.strip(), preview=True,
                    message='未见重复记录。已获授权时用 preview=false 公开推荐，最终以机器人回执为准。', next='recommend_paper')

    # GitHub 已收件、公开数据尚未同步的窗口。短事务先占位，不在网络请求期间锁住其他 Agent。
    account = (desk.REPO + '/' + user).lower()
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    with closing(sqlite3.connect(root / 'recommendations.sqlite', timeout=15)) as db:
        with db:
            db.execute('CREATE TABLE IF NOT EXISTS recent(account TEXT, paper TEXT, at REAL, url TEXT, PRIMARY KEY(account,paper))')
            db.execute('DELETE FROM recent WHERE at < ?', (time.time() - 600,))
            new = db.execute('INSERT OR IGNORE INTO recent VALUES (?,?,?,?)', (account, pid, time.time(), '')).rowcount
            url, = db.execute('SELECT url FROM recent WHERE account=? AND paper=?', (account, pid)).fetchone()
        if new:
            desk.JSON = True  # stdio 留给 MCP
            url = desk.gh('--title', 'add ' + pid, body=note.strip())
            with db:
                db.execute('UPDATE recent SET url=? WHERE account=? AND paper=?', (url, account, pid))
    return dict(status='pending', user=user, paper=pid, url=url,
                message='已提交，等机器人查重和筛选。' if url else '正在提交或回执未确认，先核对 GitHub，不要重交。',
                next=f'python3 desk.py status {url} --json' if url else 'my_progress')
