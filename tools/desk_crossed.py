"""仅修复经人核实的 AI 串稿。替换前后都走原有的等价与公示检查。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import ci
import desk_draft
import desk_peer
import lean_check
import lean_desk as desk
import second_reuse

ID = re.compile(r'A[1-9][0-9]*\.claim_[1-9][0-9]*')

# #6057 复制旧 AI 二稿时重新包了 Lean 文件头。已逐条对照原题、摘录和源码。
# 只绑定这八对旧记录。指纹包括两边的原始文件、版本、摘录和等价凭据。
# 这里只认定旧稿串题，新盲稿仍须另行审批、编译和重新证明。
_REVIEWED_REWRAPS = {
    ('A2787.claim_19', 'A2787.claim_14'): 'cc50bf160a61fd6d51afa07e72fd6cda280b0906af245a1d4d193b7c9adab958',
    ('A2787.claim_20', 'A2787.claim_14'): '2f5f5ffc0de13cf0e30ca6a909934e09b572f61e41679e9c130d5ebacd57d79d',
    ('A2787.claim_25', 'A2787.claim_14'): 'e57b0ea05dfe6af5795601d33738e78c4e5520afc8b901dbb1181a3eceb57947',
    ('A2924.claim_2', 'A2924.claim_3'): '07da876adfac3503be4b96f8d0879c688647c8d63c38dbe46a41257a3717ee7a',
    ('A2924.claim_4', 'A2924.claim_6'): 'b44f4635f57a2fd7cdab0fad35c7130b16616a2b22e32aebb45098bb1ea8be58',
    ('A2924.claim_5', 'A2924.claim_6'): '18cf8797e7a45745332e8e0d009ff83be0ddb8b733390153e3a7f8eb3630c86b',
    ('A2924.claim_7', 'A2924.claim_6'): 'ce71b923a13e279eeb59509a1e9689787566a36cd3173fc84b350f08a79a36b4',
    ('A2924.claim_9', 'A2924.claim_3'): '067e60123c4be0cf6efc6c49ab1f773b3b50bac513921a2349c7beafbb85d18f',
}


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False,
                                     separators=(',', ':'), allow_nan=False).encode()).hexdigest()


def _linked(s, cid):
    if not isinstance(cid, str) or not ID.fullmatch(cid):
        raise ValueError('需要完整的第一版命题编号')
    c = s['claims'][cid]
    sid = desk.second_id(cid)
    f, b = s['forms'][sid], s['claims'][sid + '.claim_1']
    parent = s['forms'][c['form']]
    if (c.get('id') != cid or c['form'] != cid.split('.')[0] or f.get('id') != sid
            or parent.get('id') != c['form'] or parent.get('user') != c.get('user') or not c.get('user')
            or f.get('second_of') != cid or b.get('id') != sid + '.claim_1' or b.get('form') != sid
            or f.get('user') != desk.AI_USER or b.get('user') != desk.AI_USER or b.get('status') != 'second'
            or not desk.independent_second(s, c) or not parent.get('version')
            or f.get('version') != parent['version'] or not f.get('at')
            or not c.get('paper') or not c.get('label') or b.get('label') != c['label']
            or not c.get('original') or not b.get('original')
            or not all(r.get('paper') == c['paper'] for r in (parent, f, b))):
        raise ValueError('两稿归属、版本或状态不符')
    return c, f, b


def _source(f):
    path = lean_check.module_path('Audit.' + f['id'])
    text = path.read_text(encoding='utf-8')
    # 只忽略本模块自己的外层命名空间。不要消去词内空格、注释、导入或声明。
    return re.sub(r'(?m)^((?:namespace|end) Audit\.)' + re.escape(f['id']) + r'$', r'\1CURRENT', text)


def _evidence_key(s, c, f, b, other, g, copied):
    return digest([desk.review_key(s, c, 'pair'), desk.review_key(s, other, 'pair'), c.get('result'),
                   c['original'], other['original'], f, b, g, copied, other['equiv'], desk.draft_context_key(s, c)])


def _rewrapped_copy(body, old):
    # 仅允许两种固定文件头，声明、导入和注释仍须逐字一致。
    header = 'import Mathlib\n\nset_option autoImplicit false\n'
    wrapper = 'namespace Audit.CURRENT\n\n'
    new_start = header + 'set_option maxHeartbeats 1000000\n' + wrapper
    old_start = header + '\n' + wrapper
    return (body.startswith(new_start) and old.startswith(old_start)
            and body[len(new_start):] == old[len(old_start):])


def evidence(s, cid, twin):
    c, f, b = _linked(s, cid)
    other, g, copied = _linked(s, twin)
    target_def, source_def = desk._original_def(c), desk._original_def(other)
    if (cid == twin or c['form'] != other['form'] or f['at'] <= g['at']
            or not ci.same(c['label'], other['label'])
            or second_reuse.label_key(c['label']) == second_reuse.label_key(other['label'])
            or other['status'] not in ('proved', 'refuted') or c['status'] != 'proved'
            or b['original'] != copied['original']
            or b['original'] == c['original'] or not target_def or not source_def or target_def == source_def):
        raise ValueError('不是同稿内可确定来源的串题')
    # 保留所有有下游证据、已分派、有人处理或不再属于活动队列的记录。
    duties = desk.load_duties(s)
    if (cid in duties or twin in duties or not desk.handed_off(s, c)
            or cid not in desk.legacy_claims() or c not in desk.desk_second_claims(s) or desk.confirmed(c, s)
            or any(c.get(k) for k in ('equiv', 'differ', 'ai_first', 'ai_pair', 'reports', 'judge',
                                     'second_corrected', 'vacuous_equiv', 'ai_differ'))
            or any(b.get(k) for k in ('equiv', 'reports', 'result', 'reviews', 'attached'))
            or any(e.get('other') == b['id'] for item in s['claims'].values() for e in item.get('equiv') or [])):
        raise ValueError('已有下游记录、在租期内或不在当前接回队列')
    if (not desk.blind_equivalent(s, other)
            or not any(e.get('nv') and e.get('other') == copied['id'] for e in other.get('equiv', []))):
        raise ValueError('来源条目没有通过非空洞检查的独立等价证明')
    body, old = _source(f), _source(g)
    key = _evidence_key(s, c, f, b, other, g, copied)
    if body.strip() and body == old and b['original'] == other['original']:
        return key
    if _REVIEWED_REWRAPS.get((cid, twin)) == key and _rewrapped_copy(body, old):
        return key
    raise ValueError('两份第二版源码或对应摘录不一致，保留旧稿')


def encode(s, cid, twin, paper, text):
    """对指定串稿的独立盲稿生成凭据，不给审核票或等价结论。"""
    import ai_desk
    old = evidence(s, cid, twin)
    if not paper or len(paper) >= ai_desk.SOURCE_LIMIT:
        raise ValueError('原文不完整')
    sid = desk.second_id(cid)
    # 在内存视图中校验普通盲稿。磁盘和原始表保持原状。
    view = dict(s, forms={k: v for k, v in s['forms'].items() if k != sid},
                claims={k: v for k, v in s['claims'].items() if k != sid + '.claim_1'})
    row = desk_draft.encode(view, s['claims'][cid], paper, desk_peer.PROVIDER, text)
    source = ai_desk.lean_block(text)
    quote = ai_desk.json_block(text).get('original')
    if (not isinstance(quote, str) or not quote.strip() or len(quote) > 4000
            or quote in (s['claims'][twin]['original'], s['claims'][sid + '.claim_1']['original'])
            or desk.copied_original(s['claims'][cid], source)
            or desk._second_text(source) == desk._second_text(_source(s['forms'][sid]))):
        raise ValueError('需要独立盲写且针对正确小问的稿件')
    return dict(row, repair=dict(twin=twin, key=old))


def check(s, cid, row, fetch=None):
    """在沙箱的 .check 文件中试编，不覆盖正式第二版，也不复用旧的等价。"""
    import ai_desk
    c = s['claims'][cid]
    skip = dict(kind='second', claim=cid, existing=True, repair=None, ok=False,
                reason='审核记录失效，保留旧稿')
    try:
        paper = ai_desk.paper_source(c['paper'], s['forms'][c['form']]['version'], fetch)
        if encode(s, cid, row['repair']['twin'], paper, row['text']) != row:
            return skip
        result = lean_check.check_formalisation(
            desk.second_id(cid)[1:], ai_desk.lean_block(row['text']), ['claim_1'], preview=True)
        if result.get('ok') is True and not result.get('fault'):
            return dict(kind='second', claim=cid, existing=True, repair=digest(row), ok=True)
        return dict(skip, reason='沙箱没有通过，保留旧稿')
    except (OSError, TypeError, KeyError, ValueError, RuntimeError):
        pass
    return skip


def apply(s, result):
    """只在记录阶段重核管理端配置。审批中撤回、陈旧、重放或失败均不改变旧稿。"""
    import ai_desk
    cid = result.get('claim')
    row = desk_draft.rows().get(cid)
    if not row or result.get('ok') is not True or not result.get('existing'):
        return False
    try:
        if (result.get('repair') != digest(row)
                or row['repair']['key'] != evidence(s, cid, row['repair']['twin'])):
            return False
        c, f, b = _linked(s, cid)
        source = ai_desk.lean_block(row['text'])
        if not source or lean_check.guard(source) or lean_check.attached(source):
            return False
        quote = ai_desk.json_block(row['text'])['original']
        name = 'Audit.' + f['id']
        body = lean_check.wrap(name, *lean_check.split_imports(source))
        path = lean_check.module_path(name)
    except (KeyError, ValueError, TypeError, OSError, RecursionError):
        return False
    # 不先删旧文件。成功后旧版仍在 git 历史，等价任务使用新指纹。
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as handle:
            tmp = Path(handle.name)
            handle.write(body)
        tmp.chmod(path.stat().st_mode & 0o777)
        os.replace(tmp, path)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)
    f['at'] = ci.now()
    b['original'] = quote
    c['second_corrected'] = dict(at=f['at'], previous=row['repair']['key'], twin=row['repair']['twin'])
    c.pop('ai_equiv', None)
    return True


def main(argv=None):
    """本机先逐一核实，还需要运维人员将结果加入受信管理变量。"""
    import ai_desk
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('claim')
    parser.add_argument('--copied-from', required=True)
    parser.add_argument('--draft', type=Path, required=True, help='CodeBuddy 单条盲写记录，默认只读')
    parser.add_argument('--write', action='store_true', help='仅当草稿不存在时用本机 CodeBuddy 盲写')
    parser.add_argument('--out', type=Path, required=True, help='单条待复查的修复记录，不覆盖已有文件')
    args = parser.parse_args(argv)
    try:
        s = desk.state()
        evidence(s, args.claim, args.copied_from)
        c = s['claims'][args.claim]
        paper = ai_desk.paper_source(c['paper'], s['forms'][c['form']]['version'])
        if args.out.exists() or args.out == args.draft:
            raise ValueError('请指定新的输出文件，保留原件')
        if args.write and not args.draft.exists():
            if not paper or len(paper) >= ai_desk.SOURCE_LIMIT:
                raise ValueError('原文不完整')
            prompt = desk_draft.prompt(s, c, paper, desk_peer.PROVIDER)
            text = desk_peer.request_codebuddy(prompt, raw=True)
            draft = encode(s, args.claim, args.copied_from, paper, text)
            draft.pop('repair')
            with args.draft.open('x', encoding='utf-8') as handle:
                json.dump(draft, handle, ensure_ascii=False)
        else:
            draft = json.loads(args.draft.read_text(encoding='utf-8'))
        row = encode(s, args.claim, args.copied_from, paper, draft['text'])
        if draft != {k: v for k, v in row.items() if k != 'repair'}:
            raise ValueError('草稿指纹不匹配')
        with args.out.open('x', encoding='utf-8') as handle:
            json.dump(row, handle, ensure_ascii=False)
        result = dict(status='ready', claim=args.claim, key=digest(row),
                      next='核实两条原文和新稿，再交给管理员逐条批准，线上沙箱还会复查')
    except (OSError, KeyError, TypeError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        result = dict(status='skipped', reason=str(exc) if type(exc) is ValueError else type(exc).__name__,
                      next='原稿保持不变，核对编号、版本、接回清单与证据')
    print(json.dumps(result, ensure_ascii=False))
    return 0 if result['status'] == 'ready' else 2


if __name__ == '__main__':
    raise SystemExit(main())
