"""一次 claim 请求给同一账号的多个 Agent 分工。只在写入最新 main 时决定归属。"""
import json
import os
import re

import ci
import desk
import lean_desk as ld


RECEIPTS = 'claim_batches.json'  # 每个并发位置只留最近一次派发，重跑同一 issue 不领第二轮。


def versions(papers):
    """一次查整组 arXiv 编号。没查到的和单篇领取一样，交稿时补查。"""
    result = {p: ci.PUBLISHED for p in papers if ci.is_doi(p)}
    ids = [p for p in papers if p not in result and re.fullmatch(ci.ARXIV_ID, p, re.I)]
    if ids and not os.environ.get('DESK_NO_ARXIV'):
        code, feed = ci._get(ci.ARXIV_API + ','.join(ids) + f'&max_results={len(ids)}')
        if code == 200:
            for pid, version in re.findall(r'<id>\s*https?://arxiv\.org/abs/([^<\s]+?)(v\d+)\s*</id>', feed):
                if pid in ids:
                    result[pid] = version
    return result


def parse(body):
    request = json.loads(body)
    if not isinstance(request, dict):
        raise ValueError
    slots, papers = request.get('slots'), request.get('papers')
    if (not isinstance(slots, list) or not 1 <= len(slots) <= desk.MAX_WORKERS
            or not all(type(i) is int and 1 <= i <= desk.MAX_WORKERS for i in slots)
            or len(set(slots)) != len(slots)
            or not isinstance(papers, list) or not 1 <= len(papers) <= 2 * desk.MAX_WORKERS
            or not all(isinstance(p, str) and 0 < len(p) <= 512 for p in papers)):
        raise ValueError
    limit = request.get('limit', len(slots))
    if type(limit) is not int or not 1 <= limit <= len(slots):
        raise ValueError
    return slots, list(dict.fromkeys(papers)), limit


def run(it):
    try:
        slots, papers, limit = parse(it['body'])
    except ValueError:
        return ci.say(ci.tag('请通过参与者 MCP 分配任务，检查并发数和选题。', 'rejected', reason='invalid_batch'))
    user, number = it['user'], it['number']
    s = ci.load('lean.json', {})
    s.setdefault('claims', {})
    s.setdefault('forms', {})
    leases = ci.load('claims.json', {})
    turns = ci.load(ld.TURNS, {})
    duties = ld.load_duties(s)
    receipts = ci.load(RECEIPTS, {})
    live = {v.get('slot', 1) for v in leases.values() if v.get('status') == 'claimed'
            and v.get('user', '').lower() == user.lower() and ld._hours_since(v.get('at')) < ci.LEASE_HOURS}
    tasks = {t['id'] for t in ci.load('tasks.json', [])}
    owned = {f['paper'] for f in s['forms'].values() if ci.ownership_form(f)}

    def available(pid):
        if pid not in tasks or pid in owned:
            return False
        c = leases.get(pid)
        if not c:
            return True
        return (c['status'] == 'done' and c.get('leads') or
                c['status'] == 'check' and user.lower() not in [a.lower() for a in c.get('auditors', [])])

    candidates = [pid for pid in papers if available(pid)]
    queue = ld.review_queue(s, duties, user, leases)
    assigned, blocked = [], []
    gate = None
    changed = False
    # 整批一次写入。只派满一部分时，重跑同一个 issue 也不能给空位补派第二轮。
    replay = any(receipts.get(desk.turn_key(user, i), {}).get('issue') == number for i in slots)
    for slot in slots:
        key = desk.turn_key(user, slot)
        last = receipts.get(key, {})
        if replay:
            if last.get('issue') == number:
                assigned.append(last)
            continue
        outstanding = ld.pending_reviews(s, duties, user, turns.get(key, []))
        if last.get('issue', 0) > number or slot in live or outstanding:
            blocked.append(slot)
            continue
        review = next(queue, None)
        if review:
            pid = review['paper']
            ld.set_review(turns, duties, review, user, number, slot)
            kind = 'review'
        elif candidates and not gate and limit:
            pid = candidates.pop(0)
            gate = ci.quality_gate(s, user, pid, leases)
            if gate:
                continue
            turns.pop(key, None)
            ci.reserve_paper(leases, pid, it, None, slot)
            limit -= 1
            kind = 'claim'
        else:
            continue
        item = dict(slot=slot, kind=kind, paper=pid, issue=number)
        if review:
            item['claim'] = review['id']
        receipts[key] = item
        assigned.append(item)
        changed = True

    if changed:
        for pid, version in versions([a['paper'] for a in assigned if a['kind'] == 'claim'
                                      and leases.get(a['paper'], {}).get('issue') == number]).items():
            leases[pid]['version'] = version
        # 同一个 job 写入，git push 冲突由 commit-and-reply 在最新 main 上整批重算。
        ci.save('claims.json', leases)
        ci.save(ld.DUTIES, duties)
        ci.save(ld.TURNS, turns)
        ci.save(RECEIPTS, receipts)
        ld.save_progress(s)
    reviewed = sum(a['kind'] == 'review' for a in assigned)
    msg = f'安排了 {reviewed} 条复核，领到 {len(assigned) - reviewed} 篇新论文。'
    if blocked:
        msg += f'另有 {len(blocked)} 个位置已在工作，没有重复派发。'
    if gate:
        msg += gate
    elif not assigned and not blocked:
        msg += '选中的论文暂时不可领。'
    status = 'ok' if assigned else ('blocked' if blocked or gate else 'unavailable')
    ci.say(ci.tag(msg, status, assignments=assigned, occupied=blocked,
                  message=msg, next='next_task' if assigned else ''), quiet=bool(assigned))
