"""用本机已登录的 CodeBuddy 给一条在排队的推荐做初筛。线上仍核对 Mathlib 和入池条件。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

import desk_peer

VARIABLE = 'DESK_AI_SCREEN_REVIEWS'


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False,
                                     separators=(',', ':')).encode()).hexdigest()


def encode(p, prompt, reply):
    if (p.get('status') != 'pending' or type(p.get('issue')) is not int
            or not isinstance(reply, dict) or type(reply.get('formalisable')) is not bool
            or not isinstance(reply.get('why'), str) or not reply['why'].strip()
            or any(not isinstance(reply.get(k, ''), str) for k in ('topic', 'model', 'claim'))):
        raise ValueError('推荐已处理，或初筛回复缺少明确的判断和理由')
    names = reply.get('mathlib', [])
    if (not isinstance(names, list) or len(names) > 20
            or not all(isinstance(n, str) and n.strip() for n in names)
            or (reply['formalisable'] and (not names or not reply.get('claim', '').strip()))):
        raise ValueError('初筛回复缺少命题或有效的 Mathlib 名称')
    key = digest(['screen', p, prompt, desk_peer.PROVIDER, desk_peer.MODEL])
    return dict(kind='screen', issue=p['issue'], paper=p['id'], key=key, provider=desk_peer.PROVIDER,
                model=desk_peer.MODEL, reply=reply)


def ready(proposals, prompt_for):
    """只信管理员配置。摘要、推荐理由、重试状态、提示词或模型有变化，旧回复就作废。"""
    try:
        rows = json.loads(os.environ.get(VARIABLE) or '[]')
    except (ValueError, RecursionError):
        return {}
    if not isinstance(rows, list) or not rows:
        return {}
    grouped = {}
    for row in rows:
        if isinstance(row, dict) and type(row.get('issue')) is int:
            grouped.setdefault(row['issue'], []).append(row)
    results = {}
    for p in proposals:
        matches = grouped.get(p.get('issue'), [])
        if len(matches) != 1:
            continue
        row = matches[0]
        try:
            if row == encode(p, prompt_for(p), row.get('reply')):
                results[p['issue']] = row['reply']
        except (ValueError, KeyError, TypeError, RecursionError):
            continue
    return results


def main(argv=None):
    import ai_desk
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('list', 'review', 'check'))
    parser.add_argument('issue', type=int, nargs='?')
    parser.add_argument('--out', type=Path, help='单篇回复文件，保存在仓库外')
    args = parser.parse_args(argv)
    pending = ai_desk.screens()
    if args.action == 'list':
        print(json.dumps(dict(status='ok', issues=[p['issue'] for p in pending], next='review')))
        return 0
    if not args.issue or not args.out:
        parser.error('review 和 check 需要推荐编号及 --out')
    try:
        p = next((x for x in pending if x.get('issue') == args.issue), None)
        if not p:
            raise ValueError('推荐已处理或还没到重试时间')
        prompt = ai_desk.screen_prompt(p)
        if args.out.exists():
            row = json.loads(args.out.read_text(encoding='utf-8'))
            if row != encode(p, prompt, row['reply']):
                raise ValueError('已有回复与推荐不符，不覆盖也不重抽')
        elif args.action == 'review':
            row = encode(p, prompt, desk_peer.request_codebuddy(prompt))
            with args.out.open('x', encoding='utf-8') as f:
                json.dump(row, f, ensure_ascii=False)
        else:
            raise ValueError('还没有初筛回复')
        names = ai_desk.mathlib_names()
        if not names:
            raise ValueError('本地缺少 Mathlib 索引')
        result = ai_desk.screen(p, names=names, saved=row['reply'])
        if result['ok'] != row['reply']['formalisable']:
            raise ValueError('Mathlib 核对未通过，留给线上初筛')
        print(json.dumps(dict(status='ready', issue=p['issue'], paper=p['id'], key=row['key'],
                              ok=result['ok'], next='核对后由管理员合并到 ' + VARIABLE), ensure_ascii=False))
        return 0
    except (ValueError, KeyError, TypeError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(status='skipped', reason=str(exc) if type(exc) is ValueError else type(exc).__name__,
                              next='保留原排期，检查推荐状态和本机配置'), ensure_ascii=False))
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
