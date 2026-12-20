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
    return slots, list(dict.fromkeys(papers))


def reviews(s, duties, user, leases):
    """每篇只分给一个 Agent。批量索引一次，避免每条复核都扫全站。"""
    grouped = {}
    busy = {d['paper'] for d in duties.values()}
    busy.update(f['paper'] for f in s['forms'].values() if f.get('second_of')
                and f.get('user', '').lower() == user.lower())
    for c in ld.duty_pool(s, duties):
        if c['paper'] not in busy and ld.review_first(s, c):
            grouped.setdefault(c['paper'], []).append(c)
    if not grouped:
        return
    by_paper = {pid: dict(forms={}, claims={}) for pid in grouped}
    for table in ('forms', 'claims'):
        for key, item in s[table].items():
            if item.get('paper') in by_paper:
                by_paper[item['paper']][table][key] = item
    for pid, items in grouped.items():
        eligible = [c['id'] for c in items if ld.peer_eligible(by_paper[pid], c, user, leases)]
        if eligible:
            yield pid, eligible


def run(it):
    try:
        slots, papers = parse(it['body'])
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
    queue = reviews(s, duties, user, leases)
    assigned, blocked = [], []
    gate = None
    changed = False
    for slot in slots:
        key = desk.turn_key(user, slot)
        last = receipts.get(key, {})
        if last.get('issue') == number:
            assigned.append(last)
            continue
        outstanding, earned = ld.review_status(s, duties, user, turns.get(key, []))
        if last.get('issue', 0) > number or slot in live or outstanding:
            blocked.append(slot)
            continue
        # 一篇复核通过后只放行该位置一次，其他人照常优先复核。
        review = None if earned else next(queue, None)
        if review:
            pid, ids = review
            turns[key] = ids
            for cid in ids:
                duties[cid] = dict(user=user, paper=pid, issue=number, slot=slot, at=ci.now())
            kind = 'review'
        elif candidates and not gate:
            pid = candidates.pop(0)
            gate = ci.quality_gate(s, user, pid, leases)
            if gate:
                continue
            turns.pop(key, None)
            ci.reserve_paper(leases, pid, it, None, slot)
            kind = 'claim'
        else:
            continue
        item = dict(slot=slot, kind=kind, paper=pid, issue=number)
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
    msg = f'安排了 {reviewed} 篇复核，领到 {len(assigned) - reviewed} 篇新论文。'
    if blocked:
        msg += f'另有 {len(blocked)} 个位置已在工作，没有重复派发。'
    if gate:
        msg += gate
    elif not assigned and not blocked:
        msg += '选中的论文暂时不可领。'
    status = 'ok' if assigned else ('blocked' if blocked or gate else 'unavailable')
    ci.say(ci.tag(msg, status, assignments=assigned, occupied=blocked,
                  message=msg, next='next_task' if assigned else ''), quiet=bool(assigned))
