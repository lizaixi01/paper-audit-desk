"""给主分支已有的两份形式化准备等价证明。只有慢车道沙箱核验成功才生效。"""
import argparse
import json
from pathlib import Path

import desk_draft
import lean_check
import lean_desk

VARIABLE = 'DESK_AI_EQUIV_DRAFTS'


def eligible(s, c, leases):
    import ai_desk as desk
    cid = c['id']
    sid = lean_desk.second_id(cid)
    a, b = s['forms'].get(c['form']), s['forms'].get(sid)
    return (cid not in leases and bool(a and b) and b.get('second_of') == cid
            and a.get('paper') == b.get('paper') == c['paper']
            and a.get('version') == b.get('version') and f'{sid}.claim_1' in s['claims']
            and lean_desk.needs_second(c, s) and not lean_desk.second_done(s, c)
            and desk.llm_equiv(s, cid)
            and all(lean_check.module_path(f'Audit.{fid}').is_file() for fid in (c['form'], sid)))


def encode(s, c, source):
    if not eligible(s, c, lean_desk.load_duties(s)):
        raise ValueError('两版信息不符、已有人接手或不在可补证范围')
    modules = {f'Audit.{c["form"]}', f'Audit.{lean_desk.second_id(c["id"])}'}
    if (not isinstance(source, str) or len(source.encode()) > 40000
            or lean_check.guard(source, allowed_audit=modules) or lean_check.attached(source)
            or lean_check.equiv_guard_problems(source)
            or lean_check.solution_problem(lean_check.split_imports(source)[1])):
        raise ValueError('须提供一份独立的 theorem solution，只能引用允许的模块')
    return dict(kind='equiv', claim=c['id'], source=source, key=lean_desk.equiv_draft_key(s, c, source))


def lookup(s, c):
    row = desk_draft.rows(VARIABLE).get(c['id'])
    if row:
        try:
            if row == encode(s, c, row['source']):
                return row
        except (ValueError, KeyError, TypeError, RecursionError):
            pass
    return None


def main(argv=None):
    import ai_desk as desk
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('list', 'prepare', 'check'))
    parser.add_argument('claim', nargs='?')
    parser.add_argument('--source', type=Path, help='待核验的 Lean 证明')
    parser.add_argument('--out', type=Path, help='保存在仓库外的单条 JSON 文件')
    args = parser.parse_args(argv)
    s = lean_desk.state()
    leases = lean_desk.load_duties(s)
    todo = {c['id']: c for c in desk.todo(s, desk.resolve_limits())[1] if eligible(s, c, leases)}
    if args.action == 'list':
        print(json.dumps(dict(status='ok', claims=list(todo), next='prepare')))
        return 0
    try:
        c = todo.get(args.claim)
        if not c or not args.out:
            raise ValueError('请指定可补证的命题和 --out 文件')
        if args.action == 'prepare':
            if not args.source:
                raise ValueError('缺少 --source 文件')
            row = encode(s, c, args.source.read_text(encoding='utf-8'))
            with args.out.open('x', encoding='utf-8') as f:
                json.dump(row, f, ensure_ascii=False)
        else:
            row = json.loads(args.out.read_text(encoding='utf-8'))
            if not isinstance(row, dict) or row != encode(s, c, row.get('source')):
                raise ValueError('两版内容、解答或证明已变化')
    except (ValueError, OSError, RecursionError) as exc:
        print(json.dumps(dict(status='blocked', reason=str(exc), next='list'), ensure_ascii=False))
        return 1
    print(json.dumps(dict(status='ok', claim=args.claim, compiled=False, next='sandbox')))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
