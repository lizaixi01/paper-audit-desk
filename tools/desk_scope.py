"""把人工核过的蕴含、等价作用域疑点送回内部写法复核。语法提示本身不裁决。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

VARIABLE = 'DESK_AI_SCOPE_REVIEWS'
NOTE = '请核对蕴含和等价的结合范围，以及反例代入的取值是否满足原文全部前提。'


def ambiguous(text):
    """只找同层、未用括号指明分组的写法。启发式提示，不是 Lean 解析器。"""
    import pcc_v51
    text = pcc_v51.strip_comments(re.sub(r'"(?:[^"\\]|\\.)*"', '""', text))
    arrows = [False]
    for tok in re.findall(r'<->|->|:=|[↔→()\[\]{}⟨⟩,;]', text):
        if tok in ('→', '->'):
            arrows[-1] = True
        elif tok in ('↔', '<->'):
            if arrows[-1]:
                return True
        elif tok in ('(', '[', '{', '⟨'):
            arrows.append(False)
        elif tok in (')', ']', '}', '⟩'):
            if len(arrows) > 1:
                arrows.pop()
        else:
            arrows[-1] = False
    return False


def pending(c):
    return any(r.get('auto') and r.get('scope_key') and r.get('status') == 'open'
               for r in c.get('reports') or [])


def valid_reviews(reviews):
    """沿用原判据。一张有效的一致票可解除报告，作废必须两家独立判错。"""
    import judge_votes
    if not isinstance(reviews, list) or len(reviews) not in (1, 2):
        return False
    providers, families, models = set(), set(), set()
    for vote in reviews:
        if not isinstance(vote, dict) or vote.get('verdict') not in ('problem', 'ok'):
            return False
        if vote['verdict'] == 'problem' and not (isinstance(vote.get('note'), str) and vote['note'].strip()):
            return False
        if not all(isinstance(vote.get(k), str) and vote[k].strip() for k in ('provider', 'model')):
            return False
        provider, model = vote['provider'].strip().lower(), vote['model'].strip().lower()
        providers.add(provider)
        families.add(judge_votes.family(provider, model))
        models.add(model.split('/')[-1].split(':')[0])
    return (len(providers) == len(families) == len(models) == len(reviews)
            and (len(reviews) == 2 or reviews[0]['verdict'] == 'ok'))


def prepare(s, c):
    import lean_check
    import lean_desk as desk
    import pcc_v51
    if (not c or c.get('status') != 'refuted' or not desk.confirmed(c, s) or not c.get('result')
            or c.get('judge') or c.get('judge_held') or c.get('checked') or c.get('severity_by') == 'maintainer'
            or c.get('reports') or c.get('ai_misformal') or c['id'] in desk.load_duties(s)):
        raise ValueError('需要尚未裁定、没有存票和报告的已证伪命题')
    proof = c['result'].get('module')
    if not proof:
        raise ValueError('缺少反例模块')
    src = lean_check.module_path('Audit.' + c['form']).read_text(encoding='utf-8')
    name = c['id'].split('.')[-1]
    bodies = [b['text'].partition(':=')[2] for b in pcc_v51.split_lean_blocks(pcc_v51.strip_comments(src))
              if b['short_name'] == name and b['kind'] == 'def']
    if len(bodies) != 1 or not ambiguous(bodies[0]):
        raise ValueError('未找到此命题需要核对的同层蕴含与等价')
    proof_hash = hashlib.sha256(lean_check.module_path(proof).read_bytes()).hexdigest()
    items = [desk.review_key(s, c, 'misformal'), c['result'], c.get('reviews'), proof_hash, NOTE]
    key = hashlib.sha256(json.dumps(items, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
    return dict(claim=c['id'], key=key)


def apply(s):
    """只读管理端逐条确认的输入。内部报告无个人署名、不授分、不见于独立读稿提示。"""
    import lean_desk as desk
    try:
        rows = json.loads(os.environ.get(VARIABLE) or '[]')
    except (ValueError, RecursionError):
        return []
    if not isinstance(rows, list):
        return []
    by_id = {}
    for row in rows:
        if isinstance(row, dict) and isinstance(row.get('claim'), str):
            by_id.setdefault(row['claim'], []).append(row)
    opened = []
    for cid, candidates in by_id.items():
        c = s['claims'].get(cid)
        try:
            if len(candidates) != 1 or candidates[0] != prepare(s, c):
                continue
        except (OSError, ValueError, RecursionError):
            continue
        c.setdefault('reports', []).append(dict(user=desk.AI_USER, issue=c['result'].get('issue') or 0,
                                                at=desk.ci.now(), status='open', auto=True,
                                                scope_key=candidates[0]['key'], note=NOTE))
        opened.append(cid)
    return opened


def main(argv=None):
    import lean_desk as desk
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('inspect', 'prepare', 'check'))
    p.add_argument('claim')
    p.add_argument('--out', type=Path)
    args = p.parse_args(argv)
    s = desk.state()
    try:
        row = prepare(s, s['claims'].get(args.claim))
        if args.action != 'inspect' and not args.out:
            raise ValueError('缺少 --out')
        if args.action == 'prepare':
            with args.out.open('x', encoding='utf-8') as out:
                json.dump(row, out)
        if args.action == 'check' and json.loads(args.out.read_text(encoding='utf-8')) != row:
            raise ValueError('原稿、反例或复核状态有变')
    except (ValueError, OSError, RecursionError) as exc:
        print(json.dumps(dict(status='blocked', reason=str(exc)[:180], next='inspect'), ensure_ascii=False))
        return 1
    print(json.dumps(dict(status='candidate', **row, reason=NOTE, next='核对反例和原文后交管理员确认'),
                     ensure_ascii=False))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
