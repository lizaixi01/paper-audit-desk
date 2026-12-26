"""管理员用本机 CodeBuddy 补独立票。线上只读已核对的回复，不接触本机账号。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import uuid

import judge_votes

VARIABLE = 'DESK_AI_PEER_REVIEWS'
PROVIDER = 'codebuddy'
MODEL = 'deepseek-v4.1-flash'
KINDS = ('differ', 'misformal', 'judge')


def independent(votes):
    return bool(votes) and all(
        isinstance(v, dict) and isinstance(v.get('provider'), str) and v['provider'].strip()
        and isinstance(v.get('model'), str) and v['model'].strip()
        and v['provider'].strip().lower() != PROVIDER
        and judge_votes.family(v['provider'], v['model']) != judge_votes.family(PROVIDER, MODEL)
        for v in votes
    )


def fingerprint(kind, cid, version, source, prompt, state_key, votes):
    # 第二票不看第一票的意见，指纹绑定全部前票，重新提报、换原文或前票变化后都不沿用旧回复。
    data = [kind, cid, version, source, prompt, state_key, votes, PROVIDER, MODEL]
    canonical = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(',', ':'))
    return hashlib.sha256(canonical.encode()).hexdigest()


def valid_reply(kind, cid, obj):
    if not isinstance(obj, dict):
        return False

    def text(key):
        return isinstance(obj.get(key), str) and bool(obj[key].strip())

    if kind == 'judge':
        return (text('severity') and obj['severity'].strip().lower() in ('misprint', 'minor', 'substantive')
                and text('reason'))
    if kind == 'differ':
        return (isinstance(obj.get('equivalent'), bool) and text('why')
                and (obj.get('matches_paper') == 'both' if obj['equivalent']
                     else obj.get('matches_paper') in ('first', 'second', 'neither') and text('difference')))
    if kind == 'misformal' and isinstance(obj.get('claims'), dict):
        row = obj['claims'].get(cid.split('.')[-1])
        if not isinstance(row, dict):
            return False
        if row.get('verdict') == 'problem':
            return isinstance(row.get('note'), str) and bool(row['note'].strip())
        return (row.get('verdict') == 'ok' and isinstance(row.get('checklist'), dict)
                and isinstance(row.get('readback'), str) and bool(row['readback'].strip()))
    return False


def configured_rows():
    try:
        rows = json.loads(os.environ.get(VARIABLE) or '[]')
    except (ValueError, RecursionError):
        return []
    return [r for r in rows if isinstance(r, dict)] if isinstance(rows, list) else []


def lookup(kind, cid, version, source, prompt, state_key, votes):
    """只信仓库管理端配置，不从 issue、论文、PR 内容或模型回复中读取票源。"""
    if not source or not independent(votes):
        return None
    key = fingerprint(kind, cid, version, source, prompt, state_key, votes)
    matching = [r for r in configured_rows() if r.get('claim') == cid and r.get('kind') == kind
                and r.get('key') == key]
    if len(matching) != 1:
        return None
    row = matching[0]
    if row.get('provider') != PROVIDER or row.get('model') != MODEL or not valid_reply(kind, cid, row.get('reply')):
        return None
    return row['reply'], dict(provider=PROVIDER, model=MODEL)


def encode(request, reply):
    kind, cid = request[:2]
    if not valid_reply(kind, cid, reply):
        raise ValueError('独立回复缺少判断或依据')
    return dict(kind=kind, claim=cid, key=fingerprint(*request), provider=PROVIDER, model=MODEL, reply=reply)


def parse_events(stdout, *, raw=False):
    """只取本次会话的最终结果和客户端报告的模型。拒绝调用工具或切换模型的会话。"""
    from ai_desk import json_block
    seen, sessions, results = set(), set(), []
    for line in stdout.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if not isinstance(event, dict):
            continue
        if isinstance(event.get('session_id'), str) and event['session_id']:
            sessions.add(event['session_id'])
        if event.get('type') == 'result':
            results.append(event)
        if event.get('type') == 'system' and str(event.get('model', MODEL)).lower() != MODEL:
            raise ValueError('客户端选择的模型不匹配')
        if event.get('type') in ('tool', 'tool_result', 'user') or event.get('parent_tool_use_id'):
            raise ValueError('会话中出现了其他输入')
        for d in (event, event.get('message'), event.get('event')):
            if not isinstance(d, dict):
                continue
            content = d.get('content') if isinstance(d.get('content'), list) else []
            for part in [d, d.get('content_block'), *content]:
                if isinstance(part, dict) and part.get('type') in ('tool_use', 'tool_result', 'server_tool_use'):
                    raise ValueError('会话使用了工具')
            for item in (d.get('message'), d if d is not event else None):
                if isinstance(item, dict) and isinstance(item.get('model'), str) and item['model']:
                    seen.add(item['model'].strip().lower())
    if len(sessions) != 1 or len(results) != 1 or results[0].get('is_error') or results[0].get('subtype') != 'success':
        raise ValueError('客户端没有给出唯一的成功结果')
    if seen != {MODEL}:
        raise ValueError('客户端没有确认指定模型，或曾切换模型')
    text = results[0].get('result')
    if not isinstance(text, str):
        raise ValueError('没有收到复核文本')
    return text if raw else json_block(text)


def request_codebuddy(prompt, *, instruction=None, raw=False):
    # 只用本机已登录的官方 CLI，不共享审计台的密钥、工具或仓库目录。
    env = {k: os.environ[k] for k in ('HOME', 'PATH', 'LANG', 'USER', 'TMPDIR', 'SHELL', 'SSL_CERT_FILE',
                                      'HTTPS_PROXY', 'HTTP_PROXY', 'NO_PROXY') if k in os.environ}
    args = ['codebuddy', '-p', '--model', MODEL, '--context-window', '1000000', '--effort', 'max',
            '--tools', '', '--strict-mcp-config', '--no-session-persistence', '--max-turns', '1',
            '--session-id', str(uuid.uuid4()), '--output-format', 'stream-json', '--include-partial-messages', '--verbose']
    if instruction:
        args.extend(['--append-system-prompt', instruction])
    with tempfile.TemporaryDirectory(prefix='desk-peer-') as tmp:
        reply = subprocess.run(args, cwd=tmp, env=env, input=prompt, text=True, timeout=900,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True)
    return parse_events(reply.stdout, raw=raw)


def eligible(s, kind):
    import ai_desk
    import lean_desk
    if kind == 'misformal':
        queue = ai_desk.misformal_todo(s)
    else:
        queue = ai_desk.todo(s)[2 if kind == 'judge' else 5]
    duties = lean_desk.load_duties(s)
    rows = []
    for c in queue:
        held = (c.get('judge_held') if kind == 'judge' else (c.get('ai_' + kind) or {}).get('held')) or {}
        votes = held.get('votes') if kind == 'judge' else [held.get('vote')]
        if c['id'] in duties or not independent(votes):
            continue
        if kind == 'judge' and (len(votes) > 2 or (len(votes) == 2 and votes[0]['severity'] == votes[1]['severity'])):
            continue
        rows.append(c['id'])
    return rows


def main(argv=None):
    import ai_desk
    import lean_desk
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('list', 'review', 'check'))
    parser.add_argument('kind', choices=KINDS)
    parser.add_argument('claim', nargs='?')
    parser.add_argument('--out', type=Path, help='保存单条核对结果的文件。应放在仓库外')
    args = parser.parse_args(argv)
    if args.action != 'list' and not (args.claim and args.out):
        parser.error('review 和 check 需要命题编号及 --out')
    if args.claim and not re.fullmatch(r'A[0-9]+\.claim_[0-9]+', args.claim):
        parser.error('请填写单条完整命题编号')
    s = lean_desk.state()
    candidates = eligible(s, args.kind)
    if args.action == 'list':
        print(json.dumps(dict(status='ok', kind=args.kind, claims=candidates, next='review')))
        return 0
    try:
        if args.claim not in candidates:
            raise ValueError('未找到需要独立票且无人接手的命题')
        request = ai_desk.peer_request(s, args.claim, args.kind)
        if args.out.exists():
            row = json.loads(args.out.read_text(encoding='utf-8'))
            if row != encode(request, row['reply']):
                raise ValueError('本地文件不匹配本轮请求，不覆盖也不重抽')
        elif args.action == 'review':
            reply = request_codebuddy(request[4])
            row = encode(request, reply)
            with args.out.open('x', encoding='utf-8') as f:
                json.dump(row, f, ensure_ascii=False)
        else:
            raise ValueError('本地还没有对应的回复')
        print(json.dumps(dict(status='ready', kind=row['kind'], claim=row['claim'], key=row['key'],
                              provider=PROVIDER, model=MODEL, next='核对后由管理员合并到 ' + VARIABLE),
                         ensure_ascii=False))
        return 0
    except (ValueError, KeyError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        # 不把客户端输出、登录信息或论文正文打到日志。
        print(json.dumps(dict(status='skipped', reason=str(exc) if type(exc) is ValueError else type(exc).__name__,
                              next='保留存票，检查原文、命题状态和 CodeBuddy 登录状态'), ensure_ascii=False))
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
