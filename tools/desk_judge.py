"""初次定性缺票时，复用管理员核过的 CodeBuddy 原始答复和待重算的脚本。

只接收主分支管理端给出的候选输入。版本、勘误、独立投票和重算仍走 ai_desk。
"""
import argparse
import json
import os
from pathlib import Path

import desk_draft
import desk_peer
import desk_screen
import lean_desk

VARIABLE = 'DESK_AI_JUDGE_INPUTS'
ROLES = ('first', 'latest', 'journal', 'recompute')


def check(role, reply):
    if not isinstance(reply, dict):
        return False
    if role == 'first':
        return (desk_peer.valid_reply('judge', '', reply) and len(reply['reason']) <= 800
                and set(reply) == {'severity', 'reason'})
    if role in ('latest', 'journal'):
        return (type(reply.get('unchanged')) is bool and isinstance(reply.get('quote'), str)
                and (not reply['unchanged'] or bool(reply['quote'].strip()))
                and len(reply['quote']) <= 1500 and set(reply) == {'unchanged', 'quote'})
    if role == 'recompute':
        import ai_desk
        return (set(reply) == {'script', 'fact'} and isinstance(reply['script'], str)
                and 0 < len(reply['script'].strip()) and len(reply['script'].encode()) <= 20000
                and isinstance(reply['fact'], str) and 0 < len(reply['fact'].strip()) <= 300
                and not any(w in reply['fact'] for w in ai_desk.BANNED_WORDS))
    return False


def encode(s, c, role, source, prompt, reply):
    import ai_desk
    if (role not in ROLES or not check(role, reply) or not source or len(source) >= ai_desk.SOURCE_LIMIT
            or not prompt or len(prompt) >= ai_desk.MAX_PROMPT_CHARS
            or c.get('judge') or (role == 'first' and c.get('judge_held'))
            or not lean_desk.confirmed(c, s) or c['id'] in lean_desk.load_duties(s)):
        raise ValueError('原文、回复或命题状态不符')
    # 附件只提供程序，不提供运行结果，也不是一票。
    provider, model = (('script', '') if role == 'recompute' else (desk_peer.PROVIDER, desk_peer.MODEL))
    key = desk_screen.digest([role, c['id'], lean_desk.review_key(s, c, 'judge'), c.get('result'),
                              desk_draft.sha(source), desk_draft.sha(ai_desk.solution_source(c)),
                              desk_draft.sha(prompt), provider, model, reply])
    return dict(claim=c['id'], role=role, key=key, provider=provider, model=model, reply=reply)


def rows():
    try:
        values = desk_draft.unpack(os.environ.get(VARIABLE, ''))
    except (ValueError, RecursionError):
        return {}
    unique = {}
    for row in values:
        if isinstance(row, dict) and isinstance(row.get('claim'), str) and row.get('role') in ROLES:
            k = row['claim'], row['role']
            unique[k] = row if k not in unique else None
    return {k: row for k, row in unique.items() if row}


class Inbox:
    def __init__(self, s, c, enabled, cache):
        self.s, self.c = s, c
        self.cache = cache  # 直接执行 ai_desk.py 时，__main__ 才是本轮缓存的持有者。
        self.entries = ({role: v for (cid, role), v in rows().items() if cid == c['id']}
                        if enabled and not c.get('judge') else {})
        self.used = []

    def read(self, role, prompt):
        row = self.entries.get(role)
        if not row or role in self.used:
            return None
        c = self.c
        src = self.cache.get((c['paper'], self.s['forms'][c['form']]['version']))
        try:
            if row != encode(self.s, c, role, src, prompt, row.get('reply')):
                return None
        except (ValueError, RecursionError):
            return None
        self.used.append(role)
        return row['reply']


def prepare_prompt(s, c, role):
    import ai_desk as desk
    pid = c['paper']
    args = desk.judge_args(s, c['id'])
    ver = args['version']
    source = desk.paper_source(pid, ver)
    if not source or len(source) >= desk.SOURCE_LIMIT or not args['proof'] or not args['lean']:
        raise ValueError('原文不完整或缺少 Lean 原件')
    if role == 'first':
        if c.get('judge_held'):
            raise ValueError('已有存票，不能重抽')
        prompt = desk.SEVERITY_PROMPTS[0].format(**args)
    elif role == 'recompute':
        prompt = desk.recompute_prompt(c, args)
    elif role == 'latest':
        newest = lean_desk.arxiv_latest(pid)
        if not newest or newest == ver:
            raise ValueError('没有要比对的新版')
        prompt = desk.version_prompt(c, ver, newest, desk.paper_source(pid, newest))
    else:
        pub = desk.venue.find_published_and_errata(pid) or {}
        if not pub.get('oa_pdf') or pub.get('errata') or desk.ci.is_doi(pid):
            raise ValueError('找不到可读期刊版或须先处理勘误')
        article = desk._fetch_open_text(pub['oa_pdf'])
        if not article:
            raise ValueError('没有取得期刊正文')
        prompt = desk.journal_prompt(c, ver, pub, article)
    if len(prompt) >= desk.MAX_PROMPT_CHARS:
        raise ValueError('超出完整输入上限')
    return source, prompt


def main(argv=None):
    import ai_desk as desk
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('list', 'prepare', 'check'))
    parser.add_argument('claim', nargs='?')
    parser.add_argument('--role', choices=ROLES, default='first')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--script', type=Path, help='供线上沙箱重算的 Python 文件，不在本机执行')
    parser.add_argument('--fact')
    args = parser.parse_args(argv)
    state = lean_desk.state()
    leases = lean_desk.load_duties(state)
    todo = {c['id']: c for c in desk.todo(state)[2] if not c.get('judge') and c['id'] not in leases
            and lean_desk.confirmed(c, state)}
    if args.action == 'list':
        print(json.dumps(dict(status='ok', claims=[k for k, c in todo.items()
                                                   if args.role != 'first' or not c.get('judge_held')], next='prepare')))
        return 0
    try:
        if args.claim not in todo or not args.out:
            raise ValueError('需要待定性命题及 --out')
        c = todo[args.claim]
        if args.action == 'prepare' and args.out.exists():
            raise ValueError('文件已存在，请用 check 复核')
        source, prompt = prepare_prompt(state, c, args.role)
        if args.action == 'check':
            row = json.loads(args.out.read_text(encoding='utf-8'))
            if not isinstance(row, dict) or row != encode(state, c, args.role, source, prompt, row.get('reply')):
                raise ValueError('输入或回复已变化')
        else:
            if args.role == 'recompute':
                if not args.script or not args.fact:
                    raise ValueError('需要 --script 和 --fact')
                reply = dict(script=args.script.read_text(encoding='utf-8'), fact=args.fact)
            else:
                reply = desk_peer.request_codebuddy(prompt)
            row = encode(state, c, args.role, source, prompt, reply)
            with args.out.open('x', encoding='utf-8') as f:
                json.dump(row, f, ensure_ascii=False)
    except (ValueError, OSError, RecursionError) as exc:
        print(json.dumps(dict(status='blocked', reason=str(exc)[:200], next='list'), ensure_ascii=False))
        return 1
    print(json.dumps(dict(status='ready', claim=args.claim, role=args.role, key=row['key'],
                          next='核对后提交给管理员，等待快车道核验'), ensure_ascii=False))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
