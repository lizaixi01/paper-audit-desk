"""Lean 流程的测试。大部分把 Lean 编译换成假的；最后一个用本机的 Lean 4.36 真跑（没有 lake 时跳过）。
  python3 -m unittest tools/test_lean_desk.py"""
import json, os, re, shutil, subprocess, sys, tempfile, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
os.environ['DESK_NO_ARXIV'] = '1'   # 测试不连 arXiv（子进程也继承）

FORM = '''```json
{"version": "v2", "claims": [{"name": "claim_1", "label": "Theorem 1", "original": "Every n > 1 has a prime factor."},
                              {"name": "claim_2", "label": "Lemma 2", "original": "n^2 < 10 for all n."}]}
```
```lean
import Mathlib

def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n

def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10
```'''
OK = {k: True for k in lean_desk.CHECKLIST}
OK_REVIEW = {'verdict': 'ok', 'checklist': OK, 'readback': '我从 Lean 读回：对每个自然数 n 都成立的那句话。'}


def review_body(**verdicts):
    return '```json\n' + json.dumps({'claims': verdicts}) + '\n```'


class FlowBase(unittest.TestCase):
    """临时目录里的空审计台：假的编译，act() 模拟一个 issue 事件。没有测试，给别的测试文件继承。
    PACKAGE=False：按审计包之前的规则交（不附证明也能冻结），测后面的流程；审计包本身见 test_package.py。"""
    PACKAGE = False
    REVIEW_FIRST = False  # 历史流程回归。新规则见 test_review_first.py。
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        (root / 'data').mkdir()
        (root / 'lean').mkdir()
        self.patches = [mock.patch.object(ci, 'DATA', root / 'data'), mock.patch.object(ci, 'ROOT', root),
                        mock.patch.object(lean_check, 'LEAN', root / 'lean'),
                        mock.patch.object(lean_desk, 'PACKAGE', self.PACKAGE),
                        mock.patch.object(lean_desk, 'REVIEW_FIRST', self.REVIEW_FIRST),
                        # 清仓截止时间挪到很早：测试里往前拨的时间不会碰巧落进清仓批次；测清仓的用例自己改回来
                        mock.patch.object(lean_desk, 'PEER_CUTOFF', '2000-01-01T00:00:00Z')]
        for p in self.patches:
            p.start()
        self.out = root / 'out'
        # 假的编译：形式化总是通过；证明按 self.ok 决定
        self.ok = True
        self.fake_form = mock.patch.object(lean_check, 'check_formalisation',
                                           lambda n, src, claims: dict(ok=True, fault=False, errors=[]))
        self.fake_sol = mock.patch.object(lean_check, 'check_solution',
                                          lambda n, goal, src, mods: dict(ok=self.ok, fault=False, errors=[] if self.ok else ['Type mismatch']))
        self.fake_batch = mock.patch.object(lean_check, 'check_batch_solution',
                                            lambda n, fid, src: dict(ok=self.ok, fault=False, errors=[] if self.ok else ['Type mismatch']))
        self.fake_form.start()
        self.fake_sol.start()
        self.fake_batch.start()

    def tearDown(self):
        mock.patch.stopall()
        self.tmp.cleanup()

    def act(self, title, body, user, number, cmd=None, comment=''):
        env = dict(ISSUE_TITLE=title, ISSUE_BODY=body, ISSUE_USER=user, ISSUE_NUMBER=str(number), COMMENT=comment)
        with mock.patch.dict(os.environ, env):
            kind, groups = lean_desk.parse_title(title)
            if kind == 'review' and not cmd:   # 审核只由审计台 AI 做：测试里直接按 AI 审核记录
                st = lean_desk.state()
                lines, touched, _ = lean_desk.review_claims(st, f'A{groups[0]}', json.loads(body[8:-4])['claims'], lean_desk.AI_USER, number)
                st['forms'][f'A{groups[0]}'].setdefault('coverage', dict(results=['Theorem 1', 'Lemma 2'], missing=[], at=ci.now()))
                ci.save(lean_desk.STATE, st)
                lean_desk.sync(st)
                return '\n'.join(lines)
            if cmd:
                getattr(lean_desk, cmd)()
            elif kind in ('formalise', 'prove', 'refute', 'solve', 'equiv', 'second'):
                lean_desk.check(self.out)
                lean_desk.record(self.out)
            else:
                getattr(lean_desk, kind)()
        return (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8')

    def claim(self, cid):
        return lean_desk.state()['claims'][cid]


class Flow(FlowBase):
    def test_full_flow_to_lean_confirmed(self):
        # Python 时期两人交叉一致的线索，和一条早期结果
        lead = lambda u, i: dict(paper='2501.00001', user=u, issue=i, status='accepted', confirmed=[dict(label='Lemma 2', severity='实质性')])
        ci.save('submissions.json', [lead('p', 1), lead('q', 2)])
        ci.save('findings.json', [dict(paper='2401.00009', title='early', source='ai4math')])
        lean_status = lambda: [x['lean']['status'] for x in ci.load('lean_queue.json', [])]
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.assertEqual(lean_status(), ['in_progress'])
        self.assertTrue((Path(self.tmp.name) / 'lean/Audit/A10.lean').exists())
        self.assertEqual(self.claim('A10.claim_2')['status'], 'pending')
        # 不能在冻结前证伪
        self.assertIn('还没冻结', self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 11))
        # 清单没勾全不算；勾全了冻结
        msg = self.act('review A10', review_body(claim_1=dict(OK_REVIEW, checklist=dict(OK, satisfiable=False)),
                                                 claim_2=dict(OK_REVIEW)), 'carol', 13)
        self.assertIn('没有全部勾上', msg)
        self.assertEqual((self.claim('A10.claim_1')['status'], self.claim('A10.claim_2')['status']), ('pending', 'frozen'))
        # 证伪失败不记录；成功则 refuted，但没有独立第二版之前不算 Lean 确认
        self.ok = False
        self.assertIn('没有通过 Lean 检查', self.act('refute A10.claim_2', '```lean\nimport Mathlib\n```', 'alice', 14))
        self.ok = True
        msg = self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'alice', 15)
        self.assertIn('不看这份 Lean', msg)
        self.assertIn('已经被证伪', self.act('refute A10.claim_2', '```lean\nimport Mathlib\n```', 'alice', 16))
        s = lean_desk.state()
        self.assertFalse(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        # 全篇已覆盖且无待接力 open 命题：别人不能再形式化；同一份形式化里的两条不能证等价
        self.assertIn('已经由 `alice`', self.act('formalise 2501.00001', FORM, 'erin', 19))
        self.assertIn('同一份形式化', self.act('equiv A10.claim_2 A10.claim_1', '```lean\nimport Mathlib\n```', 'frank', 21))
        # 审计台 AI 盲写第二版并证明等价 → Lean 确认
        s = lean_desk.state()
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v1', skipped=[], second_of='A10.claim_2')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER, label='Lemma 2',
                                            original='', plain='', status='second', reviews=[], reports=[], result=None,
                                            equiv=[dict(other='A10.claim_2', user=lean_desk.AI_USER, issue=10)])
        s['claims']['A10.claim_2']['equiv'].append(dict(other='A10s2.claim_1', user=lean_desk.AI_USER, issue=10))
        ci.save(lean_desk.STATE, s)
        self.assertTrue(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        self.assertFalse(self.claim('A10.claim_2').get('checked'))
        msg = self.act('refute A10.claim_2', '', 'bob', 15, cmd='maintain', comment='/checked')
        self.assertIn('进入展示厅', msg)
        self.assertTrue(self.claim('A10.claim_2')['checked'])
        # 展示厅和线索状态都由本仓库的 Lean 流程生成，早期结果保留在后面
        self.assertEqual(lean_status(), ['lean_confirmed'])
        f = ci.load('findings.json', [])
        self.assertEqual([(x['paper'], x.get('source'), x.get('ref'), x.get('issue')) for x in f],
                         [('2501.00001', 'desk', 'A10.claim_2', 15), ('2401.00009', 'ai4math', None, None)])
        # 先记基础档：自动关卡还没定性，按笔误那档 5（/checked 之前）；审核、第二版、等价是审计台 AI 做的，不计分
        s = lean_desk.state()
        s['claims']['A10.claim_2'].pop('checked')
        self.assertEqual(sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(s)), [('alice', 'audit', 4.47), ('alice', 'problem_misprint', 5)])
        # 维护者 /checked 过（或自动关卡判实质性且通过）：补到「找到问题」30（另一条没证，不算审完）
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        self.assertEqual(got, [('alice', 'audit', 4.47), ('alice', 'problem', 30)])
        board = {b['user']: b for b in ci.load('leaderboard.json', [])}
        self.assertEqual(board['alice']['lean_points'], 34.47)
        # 知名度倍数：这篇论文的所有分都乘，可以是小数，结果四舍五入
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state(), lambda p: 3.3))
        self.assertEqual(got, [('alice', 'audit', 14.76), ('alice', 'problem', 99)])
        # 判为笔误：5
        self.act('refute A10.claim_2', '', 'alice', 15, cmd='maintain', comment='/misprint')
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        self.assertIn(('alice', 'problem_misprint', 5), got)

    def test_relay_prove_and_refute_split_points_80_20(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_1=OK_REVIEW, claim_2=OK_REVIEW), 'carol', 11)
        # bob 接力证明 alice 的主定理，并接力证伪 alice 的 Lemma 2
        self.assertIn('Lean 证明通过', self.act('prove A10.claim_1', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 12))
        self.assertIn('Lean 证伪通过', self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 13))
        s = lean_desk.state()
        s['forms']['A10']['coverage'] = dict(results=['Theorem 1', 'Lemma 2'], missing=[], main='Theorem 1', at=ci.now())
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v1', skipped=[], second_of='A10.claim_2')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER, label='Lemma 2',
                                            original='', plain='', status='second', reviews=[], reports=[], result=None,
                                            equiv=[dict(other='A10.claim_2', user=lean_desk.AI_USER, issue=10)])
        s['claims']['A10.claim_2']['equiv'].append(dict(other='A10s2.claim_1', user=lean_desk.AI_USER, issue=10))
        s['claims']['A10.claim_2']['judge'] = dict(severity='实质性', passed=True, scale=3)   # 自动关卡判实质性并通过
        ci.save(lean_desk.STATE, s)
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        # 主定理 30 分和抓错 30 分：接力者 bob 拿 80%（24），原形式化者 alice 拿 20%（6）；两条审计贡献归 alice
        self.assertEqual(got, [('alice', 'audit', 4.47), ('alice', 'audit', 4.47), ('alice', 'main', 6), ('alice', 'problem', 6),
                               ('bob', 'main', 24), ('bob', 'problem', 24)])
        # 维护者判为轻微：按笔误那档，也是 5
        msg = self.act('refute A10.claim_2', '', 'alice', 15, cmd='maintain', comment='/minor')
        self.assertIn('轻微', msg)
        self.assertEqual(lean_desk.state()['claims']['A10.claim_2']['severity'], '轻微')
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        self.assertIn(('alice', 'problem_misprint', 1), got)
        self.assertIn(('bob', 'problem_misprint', 4), got)

    def test_gist_meta_change_after_check_is_rejected(self):
        """Gist 里的 meta.json 也进 digest：检查之后只改 meta、不改正文和 Lean，record 也要拒收。"""
        gid = '0123456789abcdef0123'
        url = f'https://api.github.com/gists/{gid}'
        meta = {'version': 'v2', 'claims': [{'name': 'claim_1', 'label': 'Theorem 1', 'original': 'x'}]}
        changed = {'version': 'v2', 'claims': [{'name': 'claim_1', 'label': 'Theorem 1', 'original': 'x'},
                                               {'name': 'claim_2', 'label': 'Lemma 2', 'original': 'y'}]}
        gist = lambda d: json.dumps({'owner': {'login': 'alice'},
                                     'files': {'meta.json': {'filename': 'meta.json', 'content': json.dumps(d), 'truncated': False}}})
        body = (f'https://gist.github.com/alice/{gid}\n\n```lean\nimport Mathlib\n\n'
                'def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n\n```')
        ci._FETCHED.clear()
        ci._FETCHED[url] = gist(meta)
        try:
            env = dict(ISSUE_TITLE='formalise 2501.00001', ISSUE_BODY=body, ISSUE_USER='alice',
                       ISSUE_NUMBER='10', COMMENT='')
            with mock.patch.dict(os.environ, env):
                lean_desk.check(self.out)
                ci._FETCHED[url] = gist(changed)   # 检查之后、记录之前改 Gist 里的 meta
                lean_desk.record(self.out)
            self.assertNotIn('A10', lean_desk.state()['forms'])
            self.assertIn('被改过', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))
        finally:
            ci._FETCHED.clear()

    def test_ok_review_needs_own_readback_and_as_printed(self):
        form = FORM.replace('"original": "Every n > 1 has a prime factor."}',
                            '"original": "Every n > 1 has a prime factor.", "plain": "每个大于 1 的自然数都有素因子。"}')
        self.act('formalise 2501.00001', form, 'alice', 10)
        # 没写 readback、照抄 plain、没勾 as_printed：都不算数
        msg = self.act('review A10', review_body(
            claim_1=dict(OK_REVIEW, readback='每个大于 1 的自然数，都有素因子'),
            claim_2={'verdict': 'ok', 'checklist': OK}), 'carol', 11)
        self.assertIn('照抄了形式化者的 plain', msg)
        self.assertIn('readback', msg)
        msg = self.act('review A10', review_body(claim_2=dict(OK_REVIEW, checklist=dict(OK, as_printed=False))), 'dave', 12)
        self.assertIn('as_printed', msg)
        self.assertEqual((self.claim('A10.claim_1')['status'], self.claim('A10.claim_2')['status']), ('pending', 'pending'))
        # problem 不要求 readback；ok 记下 readback
        self.act('review A10', review_body(claim_1={'verdict': 'problem', 'note': '原文只要求 n > 1'}), 'erin', 13)
        self.act('review A10', review_body(claim_2=dict(OK_REVIEW)), 'frank', 14)
        self.assertEqual(self.claim('A10.claim_1')['status'], 'disputed')
        self.assertEqual(self.claim('A10.claim_2')['reviews'][0]['readback'], OK_REVIEW['readback'])

    def test_review_that_passed_a_retired_claim_scores_nothing(self):
        s = dict(forms={'A1': dict(id='A1', user='a', paper='1', coverage=dict(results=['Theorem 1'], missing=[]))}, claims={
            'A1.claim_1': dict(id='A1.claim_1', form='A1', paper='1', user='a', status='retired', equiv=[],
                               reviews=[dict(user='r', issue=5, verdict='ok')], reports=[dict(user='m', issue=6, status='accepted')]),
            'A1.claim_2': dict(id='A1.claim_2', form='A1', paper='1', user='a', label='Theorem 1', status='proved', equiv=[],
                               reviews=[dict(user='r', issue=5, verdict='ok'), dict(user='q', issue=7, verdict='ok')],
                               reports=[], result=dict(user='p', issue=8))})
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(s))
        # r 的审核放过了后来作废的命题，整份不得分；q 是第二份 ok，没有起作用，也不计分
        # 作废的那条不算；剩下一条已证明：a 审完一篇（全覆盖、没有 open），m 的报告被采纳得更正分
        self.assertEqual(got, [('a', 'audit', 6.32), ('m', 'correct', 15)])            # 没有时间的报告是旧记录，保留旧分
        s['claims']['A1.claim_1']['reports'][0]['at'] = '2026-12-12T15:59:59Z'          # 截止前报告：旧分照算
        self.assertIn('correct', [r['kind'] for r in lean_desk.credits(s)])
        s['claims']['A1.claim_1']['reports'][0]['at'] = ci.CORRECT_UNTIL                # 截止起报告：不再计分
        self.assertNotIn('correct', [r['kind'] for r in lean_desk.credits(s)])
        s['claims']['A1.claim_1']['reports'][0].update(user='a', at='2026-12-01T00:00:00Z')   # 报自己的命题：旧规则也不加分
        self.assertNotIn('correct', [r['kind'] for r in lean_desk.credits(s)])

    def test_paper_audited_together_splits_points_by_coverage(self):
        res = ['Theorem 1', 'Lemma 2', 'Lemma 3', 'Theorem 4']
        claim = lambda f, n, user, label, status='proved': (f'{f}.claim_{n}', dict(
            id=f'{f}.claim_{n}', form=f, paper='1', user=user, label=label, status=status, equiv=[], reviews=[], reports=[],
            result=dict(kind='prove' if status == 'proved' else 'refute', user=user, issue=1)))
        s = dict(forms={
            'A1': dict(id='A1', user='a', paper='1', coverage=dict(results=res, missing=['Lemma 3', 'Theorem 4'])),
            'A2': dict(id='A2', user='b', paper='1', coverage=dict(results=res, missing=['Theorem 1', 'Lemma 2', 'Lemma 3']))},
            claims=dict([claim('A1', 1, 'a', 'Theorem 1'), claim('A1', 2, 'a', 'Lemma 2'), claim('A2', 1, 'b', 'Theorem 4')]))
        self.assertEqual(lean_desk.audited_papers(s), {})                 # Lemma 3 还没人写
        s['forms']['A3'] = dict(id='A3', user='b', paper='1', coverage=dict(results=res, missing=['Theorem 1', 'Lemma 2', 'Theorem 4']))
        s['claims'].update([claim('A3', 1, 'b', 'Lemma 3')])
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(s, lambda p: 10))
        self.assertEqual(got, [('a', 'audit', 31.62), ('a', 'audit', 31.62), ('b', 'audit', 31.62), ('b', 'audit', 31.63)])
        s['claims']['A1.claim_2']['status'] = 'frozen'
        s['claims']['A1.claim_1']['status'] = 'frozen'
        self.assertEqual(lean_desk.audited_papers(s), {})                 # 还有没证完的结论

    def test_incremental_fix_of_disputed_claim_does_not_penalize_audited_papers(self):
        res = ['Theorem 1', 'Lemma 2']
        claim = lambda f, n, user, label, status='proved': (f'{f}.claim_{n}', dict(
            id=f'{f}.claim_{n}', form=f, paper='1', user=user, label=label, status=status, equiv=[], reviews=[], reports=[],
            result=dict(kind='prove', user=user, issue=int(f[1:]), at='2026-12-16T00:00:00Z') if status == 'proved' else None))
        s = dict(
            forms={
                'A1': dict(id='A1', user='a', paper='1', issue=1, coverage=dict(results=res, missing=[])),
                'A2': dict(id='A2', user='a', paper='1', issue=2, coverage=dict(results=res, missing=['Theorem 1'])),
                'A3': dict(id='A3', user='a', paper='1', issue=3, coverage=dict(results=res, missing=['Theorem 1'])),
            },
            claims=dict([
                claim('A1', 1, 'a', 'Theorem 1', 'proved'),      # A1 里已过审且证明完
                claim('A1', 2, 'a', 'Lemma 2', 'disputed'),      # 第 1 次写错
                claim('A2', 1, 'a', 'Lemma 2', 'disputed'),      # 第 2 次增量改仍写错
                claim('A3', 1, 'a', 'Lemma 2', 'proved'),        # 第 3 次增量改过审并证明完
            ]),
        )
        # 两条历史 disputed 已被 A3 按 label 替换，不再计入未证完比例；A1.Theorem 1 + A3.Lemma 2 合并拿满 100% 审计份额
        self.assertEqual(self.shares(s), {'a': 1.0})

    def audit_state(self, forms):
        """forms：[(形式化, 用户, issue, {结论: (状态, 证完时间)}, 缺的结论)]；没写也不缺的就是写进了 skipped。"""
        res = [f'Theorem {i}' for i in range(1, 11)]
        s = dict(forms={}, claims={})
        for fid, user, issue, claims, missing in forms:
            s['forms'][fid] = dict(id=fid, user=user, issue=issue, paper='1', coverage=dict(results=res, missing=missing))
            for n, (label, (status, at)) in enumerate(claims.items(), 1):
                cid = f'{fid}.claim_{n}'
                s['claims'][cid] = dict(id=cid, form=fid, paper='1', user=user, label=label, status=status, equiv=[], reviews=[],
                                        reports=[], result=dict(kind='prove', user=user, issue=issue, at=at) if at else None)
        return s

    def shares(self, s):
        return {u: round(x, 3) for u, (x, _) in (lean_desk.paper_progress(s).get('1') or {}).get('shares', {}).items()}

    def test_recommender_scores_when_someone_else_finishes(self):
        s = self.audit_state([('A1', 'a', 1, {f'Theorem {i}': ('proved', '2026-12-01') for i in range(1, 11)}, [])])
        rec = lambda who, m=1: [(r['user'], r['points'], r['at']) for r in lean_desk.credits(s, lambda p: m, {'1': who}) if r['kind'] == 'recommend']
        self.assertEqual(rec('r'), [('r', ci.LEAN_POINTS['recommend'], '2026-12-01')])
        self.assertEqual(rec('r', 10), [('r', 50, '2026-12-01')])
        self.assertEqual(rec('A'), [])                                   # 只有推荐人自己审完：不另给
        self.assertFalse([r for r in lean_desk.credits(s) if r['kind'] == 'recommend'])   # 没人推荐
        s['claims']['A1.claim_1'].update(status='frozen', result=None)
        self.assertEqual(rec('r'), [])                                   # 还没审完：不给

    def test_recommender_scores_once_for_problem_and_audit(self):
        s = dict(claims={'A1.claim_1': dict(form='A1', status='refuted', result=dict(at='2026-12-03')),
                         'A2.claim_1': dict(form='A2', status='proved', result=dict(at='2026-12-05'))})
        rows = [dict(user='a', kind='problem', paper='1', ref='A1.claim_1'), dict(user='b', kind='audit', paper='1', ref='A2'),
                dict(user='a', kind='problem_misprint', paper='2', ref='A1.claim_1'), dict(user='a', kind='peer', paper='2', ref='A1.claim_1')]
        got = lean_desk.recommend_rows(s, rows, {'1': 'r', '2': 'r'}, lambda p: 1)
        self.assertEqual([(r['paper'], r['ref'], r['at']) for r in got], [('1', 'A1.claim_1', '2026-12-03')])   # 取最早；笔误、复核不算
        # 先交反例、后复核确认。若中途有人审完，推荐分记在更早的审完日。
        s['claims']['A1.claim_1'].update(user='a', equiv=[dict(other='second', at='2026-12-06')])
        s['claims']['second'] = dict(user='b', form='A1s1', status='second')
        self.assertEqual(lean_desk.recommend_rows(s, rows[:1], {'1': 'r'}, lambda p: 1)[0]['at'], '2026-12-06')
        self.assertEqual(lean_desk.recommend_rows(s, rows, {'1': 'r'}, lambda p: 1)[0]['at'], '2026-12-05')

    def test_recommenders_skip_scouts_and_rejected(self):
        ci.save('tasks.json', [dict(id='1', source='user', added_by='u'), dict(id='2', source='screened', added_by='scout')])
        ci.save('proposals.json', [dict(id='3', status='accepted', user='v'), dict(id='4', status='rejected', user='w')])
        self.assertEqual(lean_desk.recommenders(), {'1': 'u', '3': 'v'})

    def test_skipped_results_earn_nothing(self):
        """只证 1 条、其余 9 条写进 skipped：不算审完，只给 1/10。"""
        s = self.audit_state([('A1', 'a', 1, {'Theorem 1': ('proved', '2026-12-01')}, [])])
        self.assertFalse(lean_desk.audited_papers(s))
        self.assertEqual(self.shares(s), {'a': 0.1})
        self.assertEqual([r['points'] for r in lean_desk.credits(s, lambda p: 10) if r['kind'] == 'audit'], [20])

    def test_late_copy_of_covered_results_takes_no_share(self):
        """a 证完 9 条，b 补最后 1 条时把其余 9 条也写进 skipped，或原样重写重证一遍：a 的份额都不变。"""
        nine = {f'Theorem {i}': ('proved', '2026-12-01') for i in range(1, 10)}
        last = {'Theorem 10': ('proved', '2026-12-05')}
        a = ('A1', 'a', 1, nine, ['Theorem 10'])
        self.assertEqual(self.shares(self.audit_state([a, ('A2', 'b', 2, last, [])])), {'a': 0.9, 'b': 0.1})
        copy = {**{k: ('proved', '2026-12-05') for k in nine}, **last}
        self.assertEqual(self.shares(self.audit_state([a, ('A2', 'b', 2, copy, [])])), {'a': 0.9, 'b': 0.1})

    def test_result_goes_to_whoever_finished_first(self):
        """a 先写但还没证，b 后写先证完：归 b；a 之后再证完也不抢回，b 的分不会掉。"""
        rest = {f'Theorem {i}': ('proved', '2026-12-01') for i in range(2, 11)}
        b = ('A2', 'b', 2, {'Theorem 1': ('proved', '2026-12-03')}, [f'Theorem {i}' for i in range(2, 11)])
        for mine in (('frozen', ''), ('proved', '2026-12-09')):
            self.assertEqual(self.shares(self.audit_state([('A1', 'a', 1, {'Theorem 1': mine, **rest}, []), b])), {'a': 0.9, 'b': 0.1})

    def test_split_parts_and_proof_steps(self):
        """一条分几小条写的要全证完才算；「Proof step of Theorem …」只是证明里的一步，不算证完那条定理。"""
        rest = {f'Theorem {i}': ('proved', '2026-12-01') for i in range(3, 11)}
        s = self.audit_state([('A1', 'a', 1, {'Theorem 1 (i)': ('proved', '2026-12-01'), 'Theorem 1 (ii)': ('frozen', ''),
                                             'Proof step of Theorem 2: kernel': ('proved', '2026-12-01'), **rest}, [])])
        self.assertEqual(self.shares(s), {'a': 0.8})

    def test_label_must_name_the_result_itself(self):
        for label in ('Theorem 1', 'theorem 1 (Iso)', 'Thm. 1', 'Theorem 1 (ii)', 'Main Theorem 1', 'Theorem 1: bound', 'Theorem 1 for all n', 'PDF p. 8, Theorem 1, thm:mixed', 'pp. 3–4, Theorem 1'):
            self.assertTrue(ci.states_result('Theorem 1', label), label)
        for label in ('Proof step of Theorem 1', 'Theorem 1 proof, Case 1', 'PDF p. 5, proof of Theorem 1', 'Key step of Theorem 1',
                      'Special case of Theorem 1', 'Theorem 1, special case n = 2', 'Lemma 7, used in Theorem 1', 'Theorem 1.1',
                      'Theorem 2, Theorem 1', 'Lemma 1', 'Example after Theorem 1', 'Lemma (lem:x)', ''):
            self.assertFalse(ci.states_result('Theorem 1', label), label)
        self.assertTrue(ci.states_result('Lemma B.0.2', 'Lemma B.0.2 (Foo)'))
        self.assertTrue(ci.states_result('Corollary (after Theorem 20)', 'Corollary (after Theorem 20)'))
        self.assertFalse(ci.states_result('Corollary (after Theorem 20)', 'Theorem 20'))
        self.assertFalse(ci.states_result('Theorem 1 (i)', 'Theorem 1 (ii)'))
        self.assertTrue(ci.states_result('Theorem III.3', 'Theorem III.3 (Foo)'))
        self.assertFalse(ci.states_result('Theorem III.3', 'Theorem III.4 (Foo)'))
        self.assertFalse(ci.states_result('Theorem 4-1', 'Theorem 4-2 (Foo)'))

    def test_result_also_listed_as_skipped_is_not_done(self):
        """只证了 Theorem 1 的 (i)，把 (ii) 写进 skipped：不算证完 Theorem 1。"""
        rest = {f'Theorem {i}': ('proved', '2026-12-01') for i in range(2, 11)}
        s = self.audit_state([('A1', 'a', 1, {'Theorem 1 (i)': ('proved', '2026-12-01'), **rest}, [])])
        self.assertEqual(self.shares(s), {'a': 1.0})
        s['forms']['A1']['skipped'] = [dict(label='Theorem 1 (ii)', why='x')]
        self.assertEqual(self.shares(s), {'a': 0.9})
        for label, share in (('Theorem 1, general case n ≥ 3', 0.9), ('Remaining cases of Theorem 1', 0.9), ('Part of Theorem 1', 0.9),
                             ('Proof step of Theorem 1', 1.0), ('Remark after Theorem 1', 1.0), ('Corollary 5 of Theorem 1', 1.0)):
            s['forms']['A1']['skipped'] = [dict(label=label, why='x')]
            self.assertEqual(self.shares(s), {'a': share}, label)

    def test_leaves_open_reads_lists_and_ranges(self):
        res = [f'Theorem {i}' for i in range(1, 13)]
        for label, want in {
                'Theorem 1, Theorem 2 and Theorem 3, general n': {1, 2, 3}, 'Theorem 1 for n ≥ 3; Theorems 2–3': {1, 2, 3},
                'Theorem 1–10, general n': set(range(1, 11)), 'Theorem 1-10, general n': set(range(1, 11)),
                'Theorems 1 to 4': {1, 2, 3, 4}, 'Theorems 1, 2, and 5': {1, 2, 5}, 'Theorem 1, n = 2, 3': {1},
                'Theorem 1 for n≥3 (using compactness)': {1}, 'Theorem 1, remaining cases, see Table 2': {1},
                'Theorem 1 (ii), using Lemma 3': {1}, 'Corollary 5 of Theorem 1': set(), 'Theorem 2, as in Theorem 4': {2},
                'Remark after Theorem 1': set(), 'Theorem 1 proof, step 2': set(), 'Theorem 1 (i), (ii)': {1}, '': set()}.items():
            self.assertEqual({i for i, r in enumerate(res, 1) if ci.leaves_open(r, label)}, want, label)
        self.assertTrue(ci.leaves_open('Theorem 4-1', 'Theorem 4-1, general case'))
        self.assertFalse(ci.leaves_open('Theorem 4-2', 'Theorem 4-1, general case'))
        self.assertTrue(ci.leaves_open('Lemma 2.3', 'Lemmas 2.1–2.4'))
        self.assertTrue(ci.leaves_open('Theorem 4.2', 'Lemma 3.1, Theorem 4.2 and Corollary 4.3; Lemma 4.1 equations (4.2)'))
        self.assertTrue(ci.leaves_open('Lemma 4.1', 'Lemma 3.1, Theorem 4.2 and Corollary 4.3; Lemma 4.1 equations (4.2)'))

    def test_unproved_case_keeps_result_open(self):
        rest = {f'Theorem {i}': ('proved', '2026-12-01') for i in range(2, 11)}
        s = self.audit_state([('A1', 'a', 1, {'Theorem 1': ('proved', '2026-12-01'), 'Theorem 1, otherwise case': ('frozen', ''), **rest}, [])])
        self.assertEqual(self.shares(s), {'a': 0.9})

    def test_late_equivalence_does_not_take_back_points(self):
        """a 先交证明、等价后证出；b 中间先证完并计了分：归 b，不被抢回。"""
        rest = {f'Theorem {i}': ('proved', '2026-12-01') for i in range(2, 11)}
        s = self.audit_state([('A1', 'a', 1, {'Theorem 1': ('proved', '2026-12-01'), **rest}, []),
                              ('A2', 'b', 2, {'Theorem 1': ('proved', '2026-12-03')}, [f'Theorem {i}' for i in range(2, 11)])])
        late = s['claims']['A1.claim_1']
        with mock.patch.object(lean_desk, 'needs_second', lambda c, _s: c is late):
            self.assertEqual(self.shares(s), {'a': 0.9, 'b': 0.1})
            s['claims']['A1s1.claim_1'] = dict(late, id='A1s1.claim_1', form='A1s1', user='d', status='second', result=None)
            s['forms']['A1s1'] = dict(id='A1s1', user='d', paper='1', second_of=late['id'])
            late['equiv'] = [dict(other='A1s1.claim_1', at='2026-12-09')]
            self.assertTrue(lean_desk.proof_counts(late, s))
            self.assertEqual(self.shares(s), {'a': 0.9, 'b': 0.1})

    def test_uncounted_coverage_scores_nothing(self):
        s = dict(forms={'A1': dict(id='A1', user='a', paper='1')}, claims={
            'A1.claim_1': dict(id='A1.claim_1', form='A1', paper='1', user='a', status='frozen', equiv=[], reviews=[], reports=[])})
        s['claims']['A1.claim_1'].update(status='proved', result=dict(kind='prove', user='a', issue=1))
        self.assertEqual(lean_desk.credits(s), [])          # 审计台 AI 还没清点这篇有几条结论：不算审完
        s['forms']['A1']['coverage'] = dict(results=['Theorem 1', 'Lemma 2'], missing=['Lemma 2'])
        self.assertEqual(lean_desk.credits(s), [])          # 缺一条：不算审完
        s['forms']['A1']['coverage'] = dict(results=['Theorem 1'], missing=[], main='Theorem 1')
        s['claims']['A1.claim_1']['label'] = 'Theorem 1'
        got = sorted((r['kind'], r['points']) for r in lean_desk.credits(s))
        self.assertEqual(got, [('audit', 6.32), ('main', 30)])   # 全覆盖、证完、证的是主定理
        self.assertEqual(sorted(r['points'] for r in lean_desk.credits(s, lambda p: 10)), [63.25, 300])

    def all_skip(self, user, number, paper='2501.00001'):
        body = '```json\n' + json.dumps({'version': 'v1', 'claims': [], 'skipped': [
            {'label': 'Theorem 1', 'why': 'Mathlib 没有 LCD 码的定义'}]}) + '\n```'
        return self.act(f'formalise {paper}', body, user, number)   # 没有 Lean 代码块也收

    def pool(self):
        return {t['id']: t for t in ci.load('tasks.json', [])}

    def setup_pool(self):
        ci.save('tasks.json', [dict(id='2501.00001', topic='nt'), dict(id='2501.00002', topic='nt')])
        ci.save('overview.json', dict(open_tasks=2))
        ci.save('directions.json', [dict(id='nt', open=2)])

    def test_all_skipped_needs_two_people_to_leave_pool(self):
        self.setup_pool()
        msg = self.all_skip('alice', 40)
        self.assertIn('还要另一位参与者', msg)
        self.assertIn('"pool": "flagged"', msg)
        f = lean_desk.state()['forms']['A40']
        self.assertTrue(f['all_skipped'])
        self.assertEqual(f['skipped'][0]['why'], 'Mathlib 没有 LCD 码的定义')
        self.assertFalse((Path(self.tmp.name) / 'lean/Audit/A40.lean').exists())
        self.assertEqual([r['user'] for r in self.pool()['2501.00001']['skip_reports']], ['alice'])
        # 同一个人再交一次不算第二人
        self.assertIn('"pool": "flagged"', self.all_skip('Alice', 41))
        self.assertEqual(len(self.pool()['2501.00001']['skip_reports']), 1)
        self.assertEqual(ci.load('overview.json', {})['open_tasks'], 2)
        # 另一个人独立也全部跳过：移出待领池，计数重算
        msg = self.all_skip('bob', 42)
        self.assertIn('"pool": "removed"', msg)
        self.assertEqual(list(self.pool()), ['2501.00002'])
        self.assertEqual(ci.load('overview.json', {})['open_tasks'], 1)
        self.assertEqual(next(d for d in ci.load('directions.json', []) if d['id'] == 'nt')['open'], 1)
        self.assertEqual(lean_desk.credits(lean_desk.state()), [])   # 不计分

    def test_maintainer_can_confirm_all_skipped(self):
        self.setup_pool()
        self.all_skip('alice', 40)
        self.assertIn('只用在', self.act('formalise 2501.00002', '', 'x', 99, cmd='maintain', comment='/unformalisable'))
        msg = self.act('formalise 2501.00001', '', 'alice', 40, cmd='maintain', comment='/unformalisable')
        self.assertIn('已移出待领池', msg)
        self.assertEqual(list(self.pool()), ['2501.00002'])

    def test_formalise_releases_own_claim(self):
        lease = lambda u, at: dict(user=u, status='claimed', at=at, issue=1)
        ci.save('claims.json', {'2501.00001': lease('alice', '2026-01-01T00:00:00Z'),
                                '2501.00002': lease('alice', '2026-01-01T00:00:00Z')})
        self.act('formalise 2501.00001', FORM, 'alice', 50)
        self.assertEqual(sorted(ci.load('claims.json', {})), ['2501.00002'])   # 交了的释放，没交的还在

    def test_expire_releases_claims_already_formalised(self):
        lease = lambda u, at: dict(user=u, status='claimed', at=at, issue=1)
        self.act('formalise 2501.00001', FORM, 'alice', 51)
        at = lean_desk.state()['forms']['A51']['at']
        # 当时没释放的旧领取（交在领取之后）由 expire 兜底释放；领取在交之后的（比如重新领来改）不动，别人的不动
        ci.save('claims.json', {'2501.00001': lease('Alice', at),
                                '2501.00003': lease('bob', ci.now())})
        with mock.patch.dict('sys.modules', citations=None):
            ci.expire()
        self.assertEqual(sorted(ci.load('claims.json', {})), ['2501.00003'])
        ci.save('claims.json', {'2501.00001': lease('alice', '2999-01-01T00:00:00Z')})
        self.assertEqual(ci.release_formalised(ci.load('claims.json', {}), lean_desk.state()), [])
        self.assertLess(at, '2999')

    def test_real_formalisation_clears_skip_flag(self):
        self.setup_pool()
        self.all_skip('alice', 40)
        self.act('formalise 2501.00001', FORM, 'bob', 41)
        self.assertEqual(self.claim('A41.claim_1')['status'], 'pending')
        self.assertNotIn('skip_reports', self.pool()['2501.00001'])

    def test_all_skipped_needs_reasons(self):
        for meta, err in [({'version': 'v1', 'claims': []}, '逐条写明原因'),
                          ({'version': 'v1', 'claims': [], 'skipped': [{'label': 'Theorem 1'}]}, 'why')]:
            msg = self.act('formalise 2501.00001', '```json\n' + json.dumps(meta) + '\n```', 'alice', 42)
            self.assertIn('没有通过', msg)
            self.assertIn(err, msg)
        self.assertEqual(lean_desk.state()['forms'], {})

    def test_misformal_retire_voids_result_and_credits_reporter(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_2=dict(OK_REVIEW)), 'carol', 13)
        self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 15)
        self.act('misformal A10.claim_2', '论文说的是 n < 3 时 n^2 < 10，形式化漏了这个前提，命题变成了全称。', 'gina', 30)
        self.act('misformal A10.claim_2', '', 'maintainer', 30, cmd='maintain', comment='/retire')
        s = lean_desk.state()
        self.assertEqual(self.claim('A10.claim_2')['status'], 'retired')
        with mock.patch.object(ci, 'CORRECT_UNTIL', '9999-01-01T00:00:00Z'):   # 截止前的报告保留旧分
            kinds = sorted((r['user'], r['kind']) for r in lean_desk.credits(s))
        self.assertIn(('gina', 'correct'), kinds)
        with mock.patch.object(ci, 'CORRECT_UNTIL', '2000-01-01T00:00:00Z'):   # 截止后不计分
            self.assertNotIn('correct', [r['kind'] for r in lean_desk.credits(s)])
        self.assertNotIn('refute', [k for _, k in kinds])
        self.assertNotIn(('alice', 'formalise'), kinds)  # 唯一冻结的那条作废了

    def test_equiv_rules(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.assertIn('同一份形式化', self.act('equiv A10.claim_1 A10.claim_2', '```lean\nimport Mathlib\n```', 'b', 11))
        env = dict(ISSUE_TITLE='review A10', ISSUE_BODY='', ISSUE_USER='b', ISSUE_NUMBER='12', COMMENT='')
        with mock.patch.dict(os.environ, env):
            lean_desk.review()
        self.assertIn('审核由审计台 AI 做', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))

    def test_missing_verdict_is_a_fault_not_a_failure(self):
        env = dict(ISSUE_TITLE='formalise 2501.00001', ISSUE_BODY=FORM, ISSUE_USER='a', ISSUE_NUMBER='9')
        with mock.patch.dict(os.environ, env):
            lean_desk.record(self.out)
        self.assertIn('检查出错', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))

    def test_replies_carry_machine_readable_result(self):
        """每条机器人回复末尾都有 desk-result JSON，desk.py status 靠它判断结果。"""
        def res(msg):
            m = re.search(r'<!-- desk-result (\{.*?\}) -->', msg)
            self.assertIsNotNone(m, msg)
            return json.loads(m.group(1))
        r = res(self.act('formalise 2501.00001', FORM, 'alice', 10))
        self.assertEqual((r['kind'], r['status'], r['id'], r['claims']), ('formalise', 'ok', 'A10', ['A10.claim_1', 'A10.claim_2']))
        self.assertEqual(res(self.act('refute A10.claim_2', '```lean\nimport Mathlib\n```', 'bob', 11))['status'], 'rejected')
        self.act('review A10', review_body(claim_2=dict(OK_REVIEW)), 'carol', 12)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'frozen')
        self.ok = False
        r = res(self.act('prove A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'alice', 13))
        self.assertEqual((r['status'], r['errors']), ('fail', ['Type mismatch']))
        self.ok = True
        r = res(self.act('prove A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'alice', 14))
        self.assertEqual((r['kind'], r['status'], r['module']), ('prove', 'ok', 'Sub.S14'))
        self.assertEqual(res(self.act('misformal A10.claim_1', '论文要求 n ≥ 3，形式化漏掉了这个前提。', 'gina', 15))['status'], 'ok')
        env = dict(ISSUE_TITLE='formalise 2501.00001', ISSUE_BODY=FORM, ISSUE_USER='a', ISSUE_NUMBER='9')
        with mock.patch.dict(os.environ, env):
            lean_desk.record(self.out / 'none')
        self.assertEqual(res((Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))['status'], 'fault')

    def test_version_lookup_once_at_record(self):
        body = FORM.replace('"version": "v2", ', '')
        with mock.patch.object(ci, 'latest_version', return_value='v1') as lookup:
            self.act('formalise 1607.03015', body, 'alice', 9071)
        lookup.assert_called_once_with('1607.03015')
        self.assertEqual(lean_desk.state()['forms']['A9071']['version'], 'v1')

    def test_unavailable_version_is_not_a_lean_failure(self):
        body = FORM.replace('"version": "v2", ', '')
        msg = self.act('formalise 1607.03015', body, 'alice', 9071)
        self.assertIn('version', msg)
        self.assertNotIn('没有通过 Lean 检查', msg)
        self.assertIn('"status": "fault"', msg)
        self.assertNotIn('A9071', lean_desk.state()['forms'])


class ProblemPointsOnlyRise(unittest.TestCase):
    """找到问题的分先记基础档、定性后只升不降：以前没定性就按实质性给 30，定性成笔误又扣回 5，分数会掉。"""

    def points(self, **claim):
        c = dict(id='A1.claim_1', form='A1', paper='2501.00001', user='alice', label='Lemma 2', status='refuted',
                 reports=[], result=dict(user='alice', issue=5), **claim)
        s = dict(forms={'A1': dict(id='A1', paper='2501.00001', user='alice', issue=1)}, claims={'A1.claim_1': c})
        with mock.patch.object(lean_desk, 'confirmed', lambda c, s: True):
            return sorted((r['kind'], r['points']) for r in lean_desk.credits(s, lambda p: 10))

    def test_each_step_never_lowers_points(self):
        steps = [
            ('还没定性', {}),
            ('关卡没过', dict(judge=dict(severity='实质性', passed=False))),
            ('判为笔误', dict(severity='笔误', judge=dict(severity='笔误', passed=True))),
            ('判为轻微', dict(severity='轻微', judge=dict(severity='轻微', passed=True))),
        ]
        for name, claim in steps:
            with self.subTest(name):
                self.assertEqual(self.points(**claim), [('problem_misprint', 50)])
        sub = dict(severity='实质性', judge=dict(severity='实质性', passed=True, scale=3))
        self.assertEqual(self.points(**sub), [('problem', 300)])
        # 两档时代判的实质性还要按三档重判：判完之前不补到 30，免得重判成笔误又扣回
        self.assertEqual(self.points(severity='实质性', judge=dict(severity='实质性', passed=True)), [('problem_misprint', 50)])
        self.assertEqual(self.points(checked=dict(user='m')), [('problem', 300)])           # 维护者 /checked 过
        self.assertEqual(self.points(severity='实质性', severity_by='maintainer'), [('problem', 300)])
        self.assertEqual(self.points(severity='笔误', severity_by='maintainer', checked=dict(user='m')), [('problem_misprint', 50)])


class Overview(unittest.TestCase):
    def test_owned_unreviewed_exclude_skips_second_versions_and_reviewed_papers(self):
        forms = dict(A1=dict(paper='pending', user='alice', issue=1),
                     A2=dict(paper='pending', user='bob', issue=2),
                     A3=dict(paper='skip', user='alice', all_skipped=True),
                     A4=dict(paper='second', user='bob', second_of='A1.claim_1'),
                     A5=dict(paper='ai', user='desk-ai'),
                     A6=dict(paper='reviewed', user='alice'),
                     A7=dict(paper='disputed', user='bob'))
        claims = {p: dict(paper=p, status=s) for p, s in
                  [('pending', 'pending'), ('reviewed', 'frozen'), ('disputed', 'disputed')]}
        ov = lean_desk.overview(dict(forms=forms, claims=claims), {})
        self.assertEqual(ov['audited'], ['reviewed'])
        self.assertEqual(ov['owned_unreviewed'], {'pending': 'alice', 'disputed': 'bob'})
        claims['pending']['status'] = 'frozen'
        self.assertEqual(lean_desk.overview(dict(forms=forms, claims=claims), ov)['owned_unreviewed'],
                         {'disputed': 'bob'})

    """首页读数：口径和 web/src/lib/stats.ts 一致；内容不变就不改 updated。"""
    def test_counts_reviewed_and_published_only(self):
        claims = {
            'a': dict(id='a', paper='p1', user='u', status='frozen'),
            'b': dict(id='b', paper='p1', user='u', status='refuted', equiv=[dict(other='s')],
                      judge=dict(passed=True, publish_at='2000-01-01T00:00:00Z')),
            's': dict(id='s', paper='p1', user='desk-ai', status='second'),
            'c': dict(id='c', paper='p2', user='u', status='pending'),
            'd': dict(id='d', paper='p3', user='u', status='proved'),
        }
        with mock.patch.object(ci, 'lean_confirmed', side_effect=lambda c, cl: c['id'] == 'b'):
            ov = lean_desk.overview(dict(claims=claims), dict(open_tasks=9, papers=111, statements=1581))
            self.assertEqual(ov['audited'], ['p1', 'p3'])
            self.assertEqual(ov['statements'], 3)
            self.assertEqual((ov['confirmed'], ov['confirmed_claims']), (['p1'], 1))
            self.assertEqual(ov['found'], [dict(paper='p1', stage='published')])
            self.assertEqual(ov['misprints'], 0)
            self.assertEqual(ov['open_tasks'], 9)
            self.assertNotIn('papers', ov)   # 旧字段去掉
            again = lean_desk.overview(dict(claims=claims), dict(ov, updated='keep'))
            self.assertEqual(again['updated'], 'keep')

    def test_findings_prefers_substantive_over_newer_misprint(self):
        claims = {
            'a': dict(id='a', paper='p1', user='u', status='refuted', severity='实质性', label='A', result=dict(issue=1),
                      checked=dict(at='2026-01-01T00:00:00Z')),
            'b': dict(id='b', paper='p1', user='u', status='refuted', severity='笔误', label='B', result=dict(issue=2),
                      judge=dict(passed=True, publish_at='2026-06-01T00:00:00Z')),
        }
        for order in (['a', 'b'], ['b', 'a']):
            with mock.patch.object(ci, 'lean_confirmed', return_value=True):
                f = lean_desk.findings(dict(claims={k: claims[k] for k in order}), [])
            self.assertEqual([(x['ref'], x['sev']) for x in f], [('a', '实质性')])

    def test_findings_carry_model_note_for_physics_papers(self):
        """物理/工程论文进展示厅时带上 Lean 不核对的建模假设（AUDIT_STANDARD 第 1 节），前端据此标「物理模型未核」。"""
        claims = {'a': dict(id='a', paper='doi:10.5277/oa160312', user='u', status='refuted', severity='实质性', label='A',
                            result=dict(issue=1), checked=dict(at='2026-01-01T00:00:00Z')),
                  'b': dict(id='b', paper='2501.00001', user='u', status='refuted', severity='实质性', label='B',
                            result=dict(issue=2), checked=dict(at='2026-01-02T00:00:00Z'))}
        fields = {'doi:10.5277/oa160312': dict(doi='10.5277/oa160312', pdf='https://x/a.pdf', model='几何光学近似')}
        with mock.patch.object(ci, 'lean_confirmed', return_value=True), mock.patch.object(ci, 'paper_fields', return_value=fields):
            f = {x['paper']: x for x in lean_desk.findings(dict(claims=claims), [])}
        self.assertEqual((f['doi:10.5277/oa160312']['model'], f['doi:10.5277/oa160312']['doi']), ('几何光学近似', '10.5277/oa160312'))
        self.assertNotIn('model', f['2501.00001'])

    def test_pending_substantive_keeps_paper_out_of_misprint_section(self):
        """同一篇还有等关卡的实质性问题：首页「复核中」里已经列了，问题页不能再算「只有笔误」（否则两处不一致）。"""
        claims = {
            'm': dict(id='m', paper='p1', user='u', status='refuted', severity='笔误', label='M', result=dict(issue=2),
                      judge=dict(passed=True, publish_at='2026-01-01T00:00:00Z')),
            's': dict(id='s', paper='p1', user='u', status='refuted', severity='实质性', label='S', result=dict(issue=3)),
            't': dict(id='t', paper='p2', user='u', status='refuted', severity='笔误', label='T', result=dict(issue=4),
                      judge=dict(passed=True, publish_at='2026-01-01T00:00:00Z')),
        }
        with mock.patch.object(ci, 'lean_confirmed', return_value=True):
            ov = lean_desk.overview(dict(claims=claims), {})
            f = lean_desk.findings(dict(claims=claims), [])
        self.assertEqual(ov['found'], [dict(paper='p1', stage='pending')])
        self.assertEqual(ov['misprints'], 1)                                   # 只算 p2
        self.assertEqual([(x['paper'], x['sev']) for x in f], [('p2', '笔误')])   # p1 在「复核中」，不在「只有笔误」

    def test_passed_judge_is_published_without_waiting(self):
        # 没有公示期：过了自动关卡就是已公示，旧数据里 publish_at 在未来的也一样；有异议就撤下
        claims = {
            'b': dict(id='b', paper='p1', user='u', status='refuted', equiv=[dict(other='s')],
                      judge=dict(passed=True, publish_at='2999-01-01T00:00:00Z')),
            'e': dict(id='e', paper='p2', user='u', status='refuted', equiv=[dict(other='s')],
                      judge=dict(passed=True), reports=[dict(status='open')]),
            'f': dict(id='f', paper='p3', user='u', status='refuted', equiv=[dict(other='s')]),
        }
        with mock.patch.object(ci, 'lean_confirmed', side_effect=lambda c, cl: c['id'] in 'bef'):
            ov = lean_desk.overview(dict(claims=claims), {})
            self.assertEqual(ov['found'], [dict(paper='p1', stage='published'), dict(paper='p3', stage='pending')])
            self.assertTrue(ci.published(claims['b'], claims))
            self.assertFalse(ci.published(claims['e'], claims))

    def test_claim_view_covers_every_step(self):
        """view 是页面和 desk.py 唯一读的判定：equiv / confirmed / public 和 ci 里的三个函数一致，step 按优先级给代码。"""
        s = dict(id='s', paper='p', user='desk-ai', status='second')
        base = dict(paper='p', user='u', status='refuted', equiv=[dict(other='s')])
        cases = {
            'pub': (dict(base, judge=dict(passed=True)), True, True, 'done'),
            'checked': (dict(base, checked=dict(at='2026-01-01T00:00:00Z')), True, True, 'done'),
            'gate': (dict(base, judge=dict(passed=True), reports=[dict(status='open', auto=True)]), True, False, 'gate_review'),
            'objection': (dict(base, judge=dict(passed=True), reports=[dict(status='open', auto=True), dict(status='open')]),
                          True, False, 'reported'),
            'closed': (dict(base, judge=dict(passed=True), reports=[dict(status='rejected')]), True, True, 'done'),
            'fixed': (dict(base, judge=dict(passed=False, version=dict(corrected_in='v4'))), True, False, 'corrected'),
            'failed': (dict(base, judge=dict(passed=False, recompute=dict(ok=False))), True, False, 'gate_failed'),
            'waiting': (dict(base), True, False, 'gate_wait'),
            'alone': (dict(base, equiv=[]), False, False, ''),
            'own': (dict(base, user='desk-ai'), False, False, ''),   # 自己和自己等价不算
            'frozen': (dict(base, status='frozen'), False, False, ''),
            'proved': (dict(base, status='proved'), False, False, ''),
        }
        claims = dict({k: dict(v[0], id=k) for k, v in cases.items()}, s=s)
        for k, (_, conf, pub, step) in cases.items():
            view = ci.claim_view(claims[k], claims)
            self.assertEqual(view, dict(equiv=ci.equivalent(claims[k], claims), confirmed=conf, public=pub, step=step), k)
            self.assertEqual((view['confirmed'], view['public']),
                             (ci.lean_confirmed(claims[k], claims), ci.published(claims[k], claims)), k)
        # equiv 不看状态：证明成立的命题有独立等价也是 True（计分用），但不算 confirmed
        self.assertEqual({k: ci.claim_view(claims['proved'], claims)[k] for k in ('equiv', 'confirmed')}, dict(equiv=True, confirmed=False))
        self.assertFalse(ci.claim_view(claims['own'], claims)['equiv'])
        self.assertEqual(ci.claim_view(s, claims), dict(equiv=False, confirmed=False, public=False, step=''))

    def test_index_step_comes_from_the_same_function(self):
        """列表索引（web_data.claim_view）不另写规则：就是 ci.claim_view 的 step，空的写成 None。"""
        import web_data
        s = dict(id='s', paper='p', user='desk-ai', status='second')
        a = dict(id='a', paper='p', user='u', status='refuted', equiv=[dict(other='s')], reports=[dict(status='open')])
        claims = dict(a=a, s=s)
        self.assertEqual(web_data.claim_view(a, claims), ci.claim_view(a, claims)['step'])
        self.assertEqual(web_data.claim_view(a, claims), 'reported')
        self.assertIsNone(web_data.claim_view(s, claims))

    def test_save_state_writes_view_and_follows_the_partner(self):
        """每次保存都全部重算：搭档那条作废了，这条的 view 也跟着变（不会留着旧的「已公示」）。"""
        claims = {
            'a': dict(id='a', paper='p', user='u', status='refuted', equiv=[dict(other='s')], judge=dict(passed=True),
                      view=dict(confirmed=False, public=False, tag=dict(label='旧的', tone='neutral'))),   # 旧形状，保存时整个换掉
            's': dict(id='s', paper='p', user='desk-ai', status='second'),
        }
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(ci, 'DATA', Path(tmp)):
            lean_desk.save_state(dict(forms={}, claims=claims))
            saved = json.loads((Path(tmp) / 'lean.json').read_text(encoding='utf-8'))['claims']
            self.assertEqual(saved['a']['view'], dict(equiv=True, confirmed=True, public=True, step='done'))
            self.assertEqual(saved['s']['view']['step'], '')
            claims['s']['status'] = 'retired'
            lean_desk.save_state(dict(forms={}, claims=claims))
            saved = json.loads((Path(tmp) / 'lean.json').read_text(encoding='utf-8'))['claims']
            self.assertEqual(saved['a']['view'], dict(equiv=False, confirmed=False, public=False, step=''))

    def test_every_lean_json_write_goes_through_save_state(self):
        """lean.json 只能经 save_state 写，否则会存下没有 view 或 view 过期的数据。"""
        src = Path(lean_desk.__file__).read_text(encoding='utf-8')
        self.assertEqual(len(re.findall(r'ci\.save\(STATE\b', src)), 1)
        other = Path(ci.__file__).read_text(encoding='utf-8')   # ci.expire 复活旧账后也要保存
        self.assertEqual(re.findall(r"save\((?:lean_desk\.STATE|'lean\.json')", other), [])

    def test_overview_stages_and_problems_include_early_results(self):
        """首页和看板直接读 stages / problems：早期结果算进已公示，已在 found 里的不重复算。"""
        claims = {
            'b': dict(id='b', paper='p1', user='u', status='refuted', label='B', result=dict(issue=1), judge=dict(passed=True)),
            'f': dict(id='f', paper='p3', user='u', status='refuted', label='F', result=dict(issue=2)),
            'm': dict(id='m', paper='p4', user='u', status='refuted', severity='笔误', label='M', result=dict(issue=3),
                      judge=dict(passed=True)),
        }
        early = [dict(paper='p9', source='ai4math'), dict(paper='p1', source='ai4math'), dict(paper='p9', source='ai4math')]
        with mock.patch.object(ci, 'lean_confirmed', return_value=True):
            s = dict(claims=claims)
            ov = lean_desk.overview(s, {}, lean_desk.findings(s, early))
            self.assertEqual(ov['schema'], lean_desk.OVERVIEW_SCHEMA)
            self.assertEqual(ov['stages'], dict(published=2, pending=1, early=1, total=3))
            self.assertEqual(ov['problems'], ['p1', 'p3', 'p9'])   # 只有笔误的 p4 不算
            self.assertEqual(lean_desk.overview(s, {})['stages'], dict(published=1, pending=1, early=0, total=2))
            self.assertEqual(lean_desk.overview(s, dict(ov, updated='keep'), lean_desk.findings(s, early))['updated'], 'keep')

    def test_sections_place_each_paper_once(self):
        """问题页四块：实质性的进已公示，笔误单列，早期结果单列；等关卡的只在别处都没列时进复核中。"""
        found = [dict(paper='p1', source='desk', sev='实质性'), dict(paper='p2', source='desk', sev='笔误'),
                 dict(paper='p3', source='desk', sev='轻微'), dict(paper='p9', source='ai4math')]
        queue = [dict(paper='q1', lean=dict(status='lean_confirmed')), dict(paper='q1', lean=dict(status='lean_confirmed')),
                 dict(paper='p1', lean=dict(status='lean_confirmed')),      # 展示厅已有
                 dict(paper='w1', lean=dict(status='lean_confirmed')),      # 在等关卡
                 dict(paper='q2', lean=dict(status='in_progress'))]
        stage = dict(p1='published', w1='pending', p3='pending', w2='pending')
        self.assertEqual(lean_desk.sections(stage, found, queue),
                         dict(published=['p1', 'q1'], early=['p9'], misprints=['p2'], reviewing=['p3', 'w1', 'w2']))
        with mock.patch.object(ci, 'lean_confirmed', return_value=True):
            ov = lean_desk.overview(dict(claims={}), {}, found, queue)
        # 没有命题在等关卡时：w1 不用等，p3 只是轻微问题
        self.assertEqual(ov['sections'], dict(published=['p1', 'q1', 'w1'], early=['p9'], misprints=['p2', 'p3'], reviewing=[]))

    def test_equivalent_rejects_disputed_and_pending_partners(self):
        """等价搭档必须是有效状态（second/frozen/proved/refuted），不能用 disputed / pending / retired 凑数。"""
        for bad_status in ('disputed', 'pending', 'retired'):
            claims = {
                'a': dict(id='a', user='alice', status='refuted', equiv=[dict(other='b')]),
                'b': dict(id='b', user='bob', status=bad_status),
            }
            self.assertFalse(ci.equivalent(claims['a'], claims), bad_status)
        for good_status in ('second', 'frozen', 'proved', 'refuted'):
            claims = {
                'a': dict(id='a', user='alice', status='refuted', equiv=[dict(other='b')]),
                'b': dict(id='b', user='bob', status=good_status),
            }
            self.assertTrue(ci.equivalent(claims['a'], claims), good_status)

    def test_findings_clamps_legacy_future_publish_at_to_judge_at(self):
        """取消 7 天公示期后，旧数据残留的未来 publish_at 应回落到 judge.at，避免展示厅显示未来日期。"""
        claims = {
            'a': dict(id='a', paper='p1', user='u', status='refuted', severity='笔误', label='Thm 1',
                      result=dict(issue=1),
                      judge=dict(passed=True, at='2026-12-12T08:00:00Z', publish_at='2026-12-19T08:00:00Z')),
        }
        with mock.patch.object(ci, 'lean_confirmed', return_value=True):
            f = lean_desk.findings(dict(claims=claims), [])
        self.assertEqual(len(f), 1)
        self.assertEqual(f[0]['at'], '2026-12-12T08:00:00Z')


class Guard(unittest.TestCase):
    def test_guard_blocks_cheats_and_allows_plain_math(self):
        ok = 'import Mathlib\n\n@[simp] theorem t (n : ℕ) : n + 0 = n := by\n  set_option maxHeartbeats 400000 in simp\n'
        self.assertEqual(lean_check.guard(ok), [])
        for bad, why in [('axiom x : False', 'axiom'), ('theorem t : 1 = 1 := by native_decide', 'native'),
                         ('#eval 1', '#命令'), ('def s := "x"', '双引号'), ('@[implemented_by f] def g := 1', 'implemented_by'),
                         ('open Lean in def x := 1', 'Lean'), ('namespace Foo', 'namespace'), ('theorem t : True := sorry', 'sorry'),
                         ('set_option pp.all true', 'set_option'), ('@[instance] def i := 1', '属性'), ('elab x : term => 1', 'elab')]:
            self.assertTrue(any(why in p for p in lean_check.guard('import Mathlib\n' + bad)), bad)
        self.assertTrue(lean_check.guard('import Lean\n'))
        self.assertEqual(lean_check.guard('import Mathlib\nimport Audit.A3\n', allowed_audit={'Audit.A3'}), [])

    def test_guard_blocks_sorry_ax_notation_variants_and_zero_set_option(self):
        for bad, why in [('def x := sorryAx', 'sorry'), ('elab_rules : term', '元编程'), ('macro_rules x', '元编程'),
                         ('infixl:60 x y', 'infixl'), ('infixr:60 x y', 'infixr'),
                         ('theorem t : True := by\n  set_option maxHeartbeats 0 in trivial', '不能是 0'),
                         ('theorem t : True := by\n  set_option maxRecDepth 0 in trivial', '不能是 0')]:
            self.assertTrue(any(why in p for p in lean_check.guard('import Mathlib\n' + bad)), bad)
        ok = 'import Mathlib\ntheorem t (n : ℕ) : n ≤ n := by\n  set_option maxHeartbeats 400000 in simp\n'
        self.assertEqual(lean_check.guard(ok), [])

    def test_equiv_guard_blocks_refute_and_prove_claim_leaks_and_injects_meta_check(self):
        """等价目标禁止引用原模块 prove_claim_k / refute_claim_k，且在查询脚本里注入内核级非空洞检查。"""
        leaked = 'import Mathlib\nimport Audit.A1\nimport Audit.A1s1\ntheorem solution : Audit.A1.claim_1 ↔ Audit.A1s1.claim_1 := by\n  exact iff_of_false Audit.A1.refute_claim_1 sorry\n'
        r = lean_check.check_solution('1s1', 'Audit.A1.claim_1 ↔ Audit.A1s1.claim_1', leaked, ['Audit.A1', 'Audit.A1s1'])
        self.assertFalse(r['ok'])
        self.assertTrue(any('refute_claim_1' in e for e in r['errors']))

        leaked_batch = lean_check.check_solutions_batch([
            ('1s1', 'Audit.A1.claim_1 ↔ Audit.A1s1.claim_1',
             'import Mathlib\nimport Audit.A1\nimport Audit.A1s1\ntheorem solution : Audit.A1.claim_1 ↔ Audit.A1s1.claim_1 := by\n  have := Audit.A1.prove_claim_1\n  exact Iff.rfl\n',
             ['Audit.A1', 'Audit.A1s1']),
        ])
        self.assertFalse(leaked_batch['ok'])
        self.assertTrue(any('prove_claim_1' in e for e in leaked_batch['errors']))

        captured = []

        def fake_compile(module, source, queries, build=True):
            captured.append((source, '\n'.join(queries)))
            return True, [], f"'{module}.solution' depends on axioms: [propext]", False

        clean = 'import Mathlib.Data.Int.Basic\nimport Audit.A1\nimport Audit.A1s1\ntheorem solution : Audit.A1.claim_1 ↔ Audit.A1s1.claim_1 := Iff.rfl\n'
        with mock.patch.object(lean_check, '_lsp_enabled', return_value=False), \
             mock.patch.object(lean_check, 'compile_and_query', side_effect=fake_compile):
            ok_r = lean_check.check_solution('1s1', 'Audit.A1.claim_1 ↔ Audit.A1s1.claim_1', clean, ['Audit.A1', 'Audit.A1s1'])
        self.assertTrue(ok_r['ok'])
        self.assertTrue(captured[0][0].startswith('import Lean\n'))
        self.assertIn('_DeskEquivCheck.checkNonVacuousEquiv `Sub.S1s1 `Sub.S1s1.solution', captured[0][1])
        self.assertNotIn('import Lean', ok_r['source'])   # 落盘的 Sub 模块不含 import Lean

    def test_wrap_raises_heartbeats_without_shifting_lines_and_unwraps_clean(self):
        import ai_desk
        src = 'import Mathlib\n\ndef claim_1 : Prop := True\n'
        imports, body = lean_check.split_imports(src)
        wrapped = lean_check.wrap('Audit.A9', imports, body)
        self.assertIn(f'set_option maxHeartbeats {lean_check.MAX_HEARTBEATS}\n', wrapped)
        self.assertGreater(lean_check.MAX_HEARTBEATS, 200000)
        # 报错行号和加这一行之前一样：claim_1 在第 7 行
        self.assertEqual(wrapped.split('\n').index('def claim_1 : Prop := True'), 6)
        # 还原出来的源码不带包装加的行，能原样重新提交
        raw = ai_desk._unwrap_audit_source(wrapped)
        self.assertNotIn('set_option', raw)
        self.assertEqual(lean_check.guard(raw), [])

    def test_check_solution_uses_single_lean_pass_and_batch_formalisation_checks_once(self):
        cmds = []

        def fake_run(args, seconds):
            cmds.append(args)
            if args[:3] == ['lake', 'env', 'lean']:
                src = (lean_check.LEAN / args[3]).read_text(encoding='utf-8')
                axioms = []
                for m in re.finditer(r'#print axioms (\S+)', src):
                    axioms.append(f"'{m.group(1)}' depends on axioms: [propext, Classical.choice, Quot.sound]")
                return 0, '\n'.join(axioms), False
            return 0, '', False

        # 批量校验会把模块写进 LEAN/Audit/ 给 lake build 用：指到临时目录，别往仓库的 lean/Audit/ 留文件
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(lean_check, '_run', fake_run), \
                mock.patch.object(lean_check, 'LEAN', Path(tmp)):
            sol = lean_check.check_solution('10s1', 'True', 'import Mathlib\ntheorem solution : True := trivial\n', ['Audit.A10'])
            self.assertTrue(sol['ok'])
            # check_solution 是叶子模块，只跑 1 次 lake env lean，不再先跑 lake build
            self.assertEqual(len(cmds), 1)
            self.assertEqual(cmds[0][:3], ['lake', 'env', 'lean'])

            cmds.clear()
            b = lean_check.check_formalisations_batch([
                ('10s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                ('10s2', 'import Mathlib\ndef claim_1 : Prop := 1 = 1\n', ['claim_1']),
            ])
            self.assertTrue(b['ok'])
            self.assertEqual(sorted(b['items']), ['10s1', '10s2'])
            # 批量校验：1 次合并 lake env lean + 1 次并行 lake build，而不是 4 次独立冷启动
            self.assertEqual(len(cmds), 2)
            self.assertEqual(cmds[0][:3], ['lake', 'env', 'lean'])
            self.assertEqual(cmds[1], ['lake', 'build', 'Audit.A10s1', 'Audit.A10s2'])
            # guard 拦住作弊项时直接拒绝，不启动 Lean
            cmds.clear()
            bad = lean_check.check_formalisations_batch([
                ('10s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                ('10s2', 'import Mathlib\naxiom bad : False\ndef claim_1 : Prop := bad\n', ['claim_1']),
            ])
            self.assertFalse(bad['ok'])
            self.assertEqual(cmds, [])

            # 批量等价证明校验：2 条叶子证明只跑 1 次合并 lake env lean
            cmds.clear()
            sb = lean_check.check_solutions_batch([
                ('10s1', 'True', 'import Mathlib\ntheorem solution : True := trivial\n', ['Audit.A10']),
                ('10s2', '1 = 1', 'import Mathlib\ntheorem solution : 1 = 1 := rfl\n', ['Audit.A10']),
            ])
            self.assertTrue(sb['ok'])
            self.assertEqual(sorted(sb['items']), ['10s1', '10s2'])
            self.assertEqual(len(cmds), 1)
            self.assertEqual(cmds[0][:3], ['lake', 'env', 'lean'])
            cmds.clear()
            bad_sb = lean_check.check_solutions_batch([
                ('10s1', 'True', 'import Mathlib\ntheorem solution : True := sorry\n', ['Audit.A10']),
            ])
            self.assertFalse(bad_sb['ok'])
            self.assertEqual(cmds, [])

    def test_lsp_fast_path_and_private_fallback(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean_dir = Path(tmp) / 'lean'
            lean_dir.mkdir()
            cmds, lsp_calls = [], []

            def fake_run(args, seconds):
                cmds.append(args)
                if args[:2] == ['lake', 'build']:
                    for m in args[2:]:
                        p = lean_dir / '.lake/build/lib/lean' / (m.replace('.', '/') + '.olean')
                        p.parent.mkdir(parents=True, exist_ok=True)
                        p.write_bytes(b'o')
                    return 0, '', False
                return 0, "'Sub.S70s1.solution' depends on axioms: [propext]\n", False

            def fake_lsp(body, min_err_line=0):
                lsp_calls.append((body, min_err_line))
                out = '\n'.join(f"'{m}' depends on axioms: [propext]"
                                for m in re.findall(r'#print axioms (\S+)', body))
                return True, [], out, False

            with mock.patch.object(lean_check, 'LEAN', lean_dir), \
                    mock.patch.object(lean_check, '_run', fake_run), \
                    mock.patch.object(lean_check, '_lsp_check_body', fake_lsp), \
                    mock.patch.dict(os.environ, {'LEAN_LSP': '1'}):
                # 1) 单条和批量形式化全走 LSP，0 次子进程 lake，且落盘 Audit.A*.lean 供后续内联
                r1 = lean_check.check_formalisation('70', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1'])
                self.assertTrue(r1['ok'])
                self.assertTrue((lean_dir / 'Audit/A70.lean').exists())
                rb = lean_check.check_formalisations_batch([
                    ('70s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                    ('70s2', 'import Mathlib\ndef claim_1 : Prop := 1 = 1\n', ['claim_1']),
                ])
                self.assertTrue(rb['ok'])
                self.assertTrue((lean_dir / 'Audit/A70s1.lean').exists())
                self.assertEqual(cmds, [])

                # 2) 单条和批量 equiv 直接内联 Audit 模块进 LSP（带 min_err_line > 0），0 次子进程 lake
                rs = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                               'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                               ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(rs['ok'])
                self.assertGreater(lsp_calls[-1][1], 3)
                rsb = lean_check.check_solutions_batch([
                    ('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                     ['Audit.A70', 'Audit.A70s1']),
                    ('70s2', 'Audit.A70.claim_1 ↔ Audit.A70s2.claim_1',
                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s2.claim_1 := by simp [Audit.A70.claim_1, Audit.A70s2.claim_1]\n',
                     ['Audit.A70', 'Audit.A70s2']),
                ])
                self.assertTrue(rsb['ok'])
                self.assertEqual(cmds, [])

                # 3) private 只在无关证明体里：裁剪后不含 private，仍走 0.28s LSP 内联、0 次 lake build
                (lean_dir / 'Audit/A70.lean').write_text(
                    'import Mathlib\nset_option autoImplicit false\nnamespace Audit.A70\ndef claim_1 : Prop := True\nprivate lemma helper_p : True := trivial\ntheorem prove_claim_1 : claim_1 := helper_p\nend Audit.A70\n',
                    encoding='utf-8',
                )
                r_pruned = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                                     ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_pruned['ok'])
                self.assertEqual(cmds, [])

                # 4) Audit 目标命题依赖 private def / private instance：
                #    - 证明体未引用任何 private 标识符时：安全脱去 private（instance → local instance）直接走 0.28s LSP，0 次 lake build
                #    - 证明体直接引用 private 标识符 h 时：lsp_only=True 跳过，正常模式回退多文件 lake build 严格检查可见性
                (lean_dir / 'Audit/A70.lean').write_text(
                    'import Mathlib\nset_option autoImplicit false\nnamespace Audit.A70\nprivate def h : Nat := 1\nprivate instance : Inhabited Unit := ⟨()⟩\ndef claim_1 : Prop := h = 1\nend Audit.A70\n',
                    encoding='utf-8',
                )
                r_safe_priv = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                        'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                                        ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_safe_priv['ok'])
                self.assertEqual(cmds, [])
                self.assertIn('local instance', lsp_calls[-1][0])
                self.assertNotIn('private', lsp_calls[-1][0])

                cheat_sol = 'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := by simp [Audit.A70.h]\n'
                r_skip = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                   cheat_sol, ['Audit.A70', 'Audit.A70s1'], lsp_only=True)
                self.assertFalse(r_skip['ok'])
                self.assertEqual(cmds, [])
                r_priv = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                   cheat_sol, ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_priv['ok'])
                self.assertEqual(cmds[0][0:2], ['lake', 'build'])
                self.assertEqual(cmds[1][0:3], ['lake', 'env', 'lean'])

                # 4) LSP 返回 None（例如前缀冲突或进程异常）同样干净回退子进程
                cmds.clear()
                (lean_dir / 'Audit/A70.lean').write_text(r1['source'], encoding='utf-8')
                with mock.patch.object(lean_check, '_lsp_check_body', lambda body, min_err_line=0: None):
                    r_fb = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                                     ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_fb['ok'])
                self.assertEqual(cmds[0][0:3], ['lake', 'env', 'lean'])

    def test_pruning_does_not_leave_orphan_doc_comments(self):
        src = ('import Mathlib\nnamespace Audit.A77\n'
               'def first : Prop := True\n'
               '/-- A nested /- comment -/ with a closing dash --/\n'
               'def claim_1 : Prop := first\n'
               '/-- Next claim\nlemma misleading : True := trivial\n-/\n'
               'def claim_2 : Prop := False\nend Audit.A77')
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'A77.lean'
            with mock.patch.object(lean_check, 'module_path', return_value=p):
                p.write_text(src, encoding='utf-8')
                body = lean_check._unwrap_audit_for_inline('Audit.A77', target_claims={'claim_1'})
                self.assertIn('def first : Prop := True', body)
                self.assertIn('def claim_1 : Prop := first', body)
                self.assertTrue(body.endswith('end Audit.A77'))
                for dropped in ('/-', 'claim_2', 'misleading'):
                    self.assertNotIn(dropped, body)
                self.assertEqual(p.read_text(encoding='utf-8'), src)
                for extra in ('/- unclosed', 'def text := "/-"'):
                    p.write_text(src + '\n' + extra, encoding='utf-8')
                    self.assertIsNone(lean_check._unwrap_audit_for_inline('Audit.A77'))

    def test_pruning_scoped_options_keeps_them_with_their_command(self):
        start = 'namespace Audit.A80\nset_option pp.universes true\n'
        keep = ('set_option maxRecDepth 256 in\n'
                'lemma helper : 1 = 1 := rfl\n'
                'def claim_1 : Prop := 1 = 1\n')
        drop = ('set_option maxHeartbeats 400000 in\n'
                'set_option maxRecDepth 1000000 in\n\n'
                'theorem unused : True := by trivial\n')
        end = 'end Audit.A80'
        for src in (start + drop + keep + end, start + keep + drop + end):
            for prune in (False, True):
                def trim(refs):
                    return lean_check.strip_unused_proofs(src, refs, {'claim_1'}, prune_defs=prune)
                self.assertEqual(trim('helper'), start + keep + end)
                self.assertEqual(trim('helper unused'), src)
        inline = 'set_option pp.all true in #check Nat\n'
        self.assertEqual(lean_check.strip_unused_proofs(start + inline + drop + end), start + inline + end)

    def test_pruning_scoped_omit_include_stay_with_command(self):
        start = ('namespace Audit.A80\nvariable {V : Type} [DecidableEq V] [Fintype V]\n'
                 'variable (p q : Prop) (hp : p) (hq : q)\ninclude hp\n')
        # A3805 的 omit 原来挂在前一块上，删掉定理时会套到 variable，使 X、Y 离开作用域。
        nxt = 'variable {X Y : Type}\ndef claim_1 : Prop := ∀ _ : X, True\nend Audit.A80'
        for prefix in ('omit [DecidableEq V] in\n',
                       'omit [Fintype V] [DecidableEq V] in\n\n',
                       'omit hp in\nset_option maxRecDepth 400 in\n',
                       'set_option maxRecDepth 400 in\ninclude hq in\n'):
            kept = 'lemma kept : True := trivial\n'
            other = prefix + 'theorem helper : True := trivial\n'
            for prune in (False, True):
                def trim(src, refs):
                    return lean_check.strip_unused_proofs(src, refs, {'claim_1'}, prune_defs=prune)
                with self.subTest(prefix=prefix, prune=prune):
                    both = start + kept + other + nxt
                    self.assertEqual(trim(both, 'kept'), start + kept + nxt)
                    self.assertEqual(trim(both, 'helper'), start + other + nxt)
                    self.assertEqual(trim(both, ''), start + nxt)
                    self.assertEqual(trim(both, 'helper kept'), both)

    def test_pruning_preserves_global_and_inline_omit_include(self):
        start = 'namespace Audit.A80\nvariable (p q : Prop) (hp : p) (hq : q)\n'
        cmds = ('include hp hq\nomit hp\n'
                'include hp in theorem first : p := hp\n'
                'omit hq in theorem second : True := trivial\n')
        end = 'def claim_1 : Prop := True\nend Audit.A80'
        src = start + 'lemma ignored : True := trivial\n' + cmds + 'lemma unused : True := trivial\n' + end
        self.assertEqual(lean_check.strip_unused_proofs(src), start + cmds + end)

    def test_pruning_scoped_open_follows_its_declaration(self):
        header = 'namespace Audit.A80\nopen Finset\nopen scoped Classical\n'
        claim = 'def claim_1 : Prop := True\n'
        end = 'end Audit.A80'
        for prefix in ('open Polynomial in\n', 'open scoped BigOperators Matrix in\n\n',
                       'open Foo.Bar Baz in\n', 'open ProbabilityTheory hiding moment in\n',
                       'open A.B (first second) in\n', 'open Finset in\nopen scoped BigOperators in\n',
                       'set_option maxRecDepth 400 in\nopen MvPolynomial in\n'):
            aux = prefix + 'theorem helper : True := trivial\n'
            for prune in (False, True):
                for left, right in ((header, claim + end), (header + claim, end)):
                    with self.subTest(prefix=prefix, prune=prune, end=right == end):
                        src = left + aux + right
                        self.assertEqual(lean_check.strip_unused_proofs(src, '', {'claim_1'}, prune), left + right)
                        self.assertEqual(lean_check.strip_unused_proofs(src, 'helper', {'claim_1'}, prune), src)

    def test_pruning_open_keeps_inline_commands_and_dependencies(self):
        header = ('namespace Audit.A80\nopen Classical\n'
                  'open Finset in def foo : Nat := 0\n'
                  'open Finset in\n  def bar : Nat := 0\n')
        used = 'open Nat in\ndef base : Nat := succ 0\n'
        end = 'def claim_1 : Prop := base = 1\nend Audit.A80'
        other = 'open Nat in\ndef unused := succ 1\n'
        src = header + used + other + end
        self.assertEqual(lean_check.strip_unused_proofs(src, '', {'claim_1'}, True), header + used + end)
        self.assertEqual(lean_check.strip_unused_proofs(src, '', {'claim_1'}, False), src)

    def test_qualified_claim_does_not_pull_in_other_modules_namesake(self):
        mods = ['Audit.A81', 'Audit.A81s17']
        first = ('import Mathlib\nnamespace Audit.A81\n'
                 'def helper (n : Nat) := n + 1\n'
                 'def claim_1 : Prop := helper 0 = 1\n'
                 'def claim_17 : Prop := True\nend Audit.A81\n')
        other = ('import Mathlib\nnamespace Audit.A81s17\n'
                 'def claim_1 : Prop := True\nend Audit.A81s17\n')
        goal = 'Audit.A81.claim_17 ↔ Audit.A81s17.claim_1'
        with tempfile.TemporaryDirectory() as tmp:
            paths = {m: Path(tmp) / (m + '.lean') for m in mods}
            for name, src in zip(mods, [first, other]):
                paths[name].write_text(src, encoding='utf-8')

            def inline(extra=''):
                return lean_check._inline_audit_blocks(
                    mods, extra_refs=goal + '\n' + extra,
                    target_by_mod=lean_check._target_claims_by_module(mods, goal))

            with mock.patch.object(lean_check, 'module_path', side_effect=paths.__getitem__):
                body = inline()
                self.assertEqual(body.count('def claim_1 :'), 1)
                self.assertIn('def claim_17 : Prop := True', body)
                self.assertNotIn('def helper', body)
                for ref in ('claim_1', 'Audit.A81.claim_1'):
                    self.assertIn('def helper', inline(ref))
                paths[mods[0]].write_text(first.replace(':= True', ':= claim_1'), encoding='utf-8')
                self.assertIn('def helper', inline())

    def test_pruning_deriving_follows_its_type(self):
        start = 'namespace Audit.A80\n'
        keep = ('inductive Choice where\n| x | y\nderiving DecidableEq\n'
                'def claim_1 : Prop := Choice.x ≠ Choice.y\n')
        drop = ('set_option maxRecDepth 512 in\n'
                'structure MetaInfo where\n  count : Nat\n\nderiving DecidableEq, Repr\n')
        end = 'end Audit.A80'
        for src in (start + drop + keep + end, start + keep + drop + end):
            self.assertEqual(lean_check.strip_unused_proofs(src, '', {'claim_1'}, prune_defs=True),
                             start + keep + end)
            self.assertEqual(lean_check.strip_unused_proofs(src, 'MetaInfo', {'claim_1'}, prune_defs=True), src)
            self.assertEqual(lean_check.strip_unused_proofs(src, '', {'claim_1'}), src)

    def test_pruning_standalone_deriving_instance_is_independent(self):
        keep = 'inductive Choice where\n| x | y\n'
        unused = 'structure Other where\n  n : Nat\nderiving Repr\n'
        command = 'deriving instance DecidableEq for Choice\ndef claim_1 : Prop := True'
        self.assertEqual(lean_check.strip_unused_proofs(keep + unused + command, '', {'claim_1'}, prune_defs=True),
                         keep + command)

    def test_pruning_follows_qualified_unicode_fields(self):
        header = 'namespace Audit.A81\n'
        unused = 'def Tensor.nat := True\ndef Tensor.γ_nat := True\n'
        used = ('def Tensor.η_nat := True\n'
                'def Tensor.step := Tensor.η_nat\n'
                'def claim_1 : Prop := Tensor.step\n')
        end = 'end Audit.A81'
        self.assertEqual(lean_check.strip_unused_proofs(
            header + unused + used + end, '', {'claim_1'}, True), header + used + end)

    def test_extra_refs_preserve_unicode_projections_and_primes(self):
        header = 'namespace Audit.A81\n'
        body = 'def claim_1 : Prop := True\nend Audit.A81'
        names = ('η_nat', "η_nat'", '非空', 'nat')
        helpers = [f'lemma Tensor.{name} : True := trivial\n' for name in names]
        src = header + ''.join(helpers) + body
        for prune in (False, True):
            for name, helper in zip(names, helpers):
                with self.subTest(prune=prune, name=name):
                    self.assertEqual(lean_check.strip_unused_proofs(
                        src, f'exact T.{name}', {'claim_1'}, prune), header + helper + body)

    def test_pruning_follows_primed_types_and_projections(self):
        header = 'namespace Audit.A80\n'
        unused = 'def Box := Nat\ndef Box.val := 0\n'
        used = ("structure Box' where\n  x : Nat\n"
                "def Box'.val' (b : Box') := b.x\n"
                "def measure (b : Box') := b.val'\n"
                "def claim_1 : Prop := ∀ b : Box', measure b = b.x\n")
        end = 'end Audit.A80'
        got = lean_check.strip_unused_proofs(header + unused + used + end, '', {'claim_1'}, True)
        self.assertEqual(got, header + used + end)

    def test_extra_refs_preserve_distinct_trailing_primes(self):
        header = 'namespace Audit.A80\n'
        body = 'def claim_1 : Prop := True\nend Audit.A80'
        helpers = [f'lemma {s} : True := trivial\n' for s in ('step', "step'", "step''")]
        src = header + ''.join(helpers) + body
        for prune in (False, True):
            for name, helper in zip(('step', "step'", "step''"), helpers):
                with self.subTest(prune=prune, name=name):
                    self.assertEqual(lean_check.strip_unused_proofs(
                        src, f'exact Audit.A80.{name}', {'claim_1'}, prune), header + helper + body)

    def test_private_primed_names_use_the_original_module_when_referenced(self):
        src = "private def helper' := 1\ndef claim_1 : Prop := helper' = 1"
        self.assertIsNone(lean_check._sanitize_private_for_inline(src, "exact Audit.A80.helper'"))
        self.assertEqual(lean_check._sanitize_private_for_inline(src, "exact helper''"),
                         src.removeprefix('private '))

    def test_strip_unused_proofs_keeps_def_deps_and_drops_attached_theorems(self):
        src = (
            'namespace Audit.A80\n'
            'lemma helper_for_def : 1 + 1 = 2 := rfl\n'
            'def myVal : {n : ℕ // n = 2} := ⟨1 + 1, helper_for_def⟩\n'
            'def claim_1 : Prop := myVal.1 = 2\n'
            'def claim_2 : Prop := True\n'
            'lemma unused_proof_helper : 2 = 2 := rfl\n'
            'theorem prove_claim_1 : claim_1 := by\n'
            '  have := unused_proof_helper\n'
            '  exact rfl\n'
            'end Audit.A80\n'
        )
        pruned = lean_check.strip_unused_proofs(src)
        self.assertIn('lemma helper_for_def', pruned)
        self.assertIn('def claim_1', pruned)
        self.assertIn('def claim_2', pruned)
        self.assertNotIn('lemma unused_proof_helper', pruned)
        self.assertNotIn('theorem prove_claim_1', pruned)
        # 指定 target_claims={'claim_1'} 时顺带滤掉无关的 claim_2
        only1 = lean_check.strip_unused_proofs(src, target_claims={'claim_1'})
        self.assertIn('def claim_1', only1)
        self.assertNotIn('def claim_2', only1)
        # extra_refs 引用了 unused_proof_helper 时自动保留它
        with_ref = lean_check.strip_unused_proofs(src, extra_refs='exact Audit.A80.unused_proof_helper')
        self.assertIn('lemma unused_proof_helper', with_ref)
        # prune_defs=True 时仅保留目标命题的传递依赖锥，无关的辅助 def 也会一并裁掉
        src_multi = (
            'namespace Audit.A81\n'
            'def usedHelper : ℕ := 7\n'
            'def claim_1 : Prop := usedHelper = 7\n'
            'def unrelatedHeavyHelper : ℕ := 999\n'
            'def claim_2 : Prop := unrelatedHeavyHelper = 999\n'
            'end Audit.A81\n'
        )
        cone = lean_check.strip_unused_proofs(src_multi, target_claims={'claim_1'}, prune_defs=True)
        self.assertIn('def usedHelper', cone)
        self.assertIn('def claim_1', cone)
        self.assertNotIn('def unrelatedHeavyHelper', cone)
        self.assertNotIn('def claim_2', cone)


@unittest.skipUnless(shutil.which('lake') and (lean_check.LEAN / '.lake' / 'packages' / 'mathlib').exists(), '本机没有 Lean/Mathlib')
class RealLean(unittest.TestCase):
    """用真 Lean：形式化 → 证伪 / 证明 / 类型不对 / 作弊。"""

    def tearDown(self):
        for p in ('Audit/A990001.lean', 'Sub/S990002.lean', 'Sub/S990003.lean', 'Sub/S990004.lean'):
            (lean_check.LEAN / p).unlink(missing_ok=True)

    def test_kernel_checks_goal_and_axioms(self):
        src = FORM.split('```lean\n')[1].split('\n```')[0]
        r = lean_check.check_formalisation(990001, src, ['claim_1', 'claim_2'])
        self.assertTrue(r['ok'], r)
        lean_check.module_path('Audit.A990001').write_text(r['source'], encoding='utf-8')
        refute = 'import Mathlib\n\ntheorem solution : ¬ Audit.A990001.claim_2 := by\n  intro h\n  have := h 4\n  norm_num at this\n'
        self.assertTrue(lean_check.check_solution(990002, '¬ Audit.A990001.claim_2', refute, ['Audit.A990001'])['ok'])
        wrong = 'import Mathlib\n\ntheorem solution : Audit.A990001.claim_1 ∨ True := Or.inr trivial\n'
        r = lean_check.check_solution(990003, 'Audit.A990001.claim_1', wrong, ['Audit.A990001'])
        self.assertFalse(r['ok'])
        self.assertFalse(r['fault'])
        cheat = 'import Mathlib\n\ntheorem solution : Audit.A990001.claim_2 := by\n  sorry\n'
        self.assertFalse(lean_check.check_solution(990004, 'Audit.A990001.claim_2', cheat, ['Audit.A990001'])['ok'])


    def test_equiv_checker_blocks_vacuous_and_keeps_structural(self):
        """等价证明的非空洞检查：结构性等价放行；各自证假 / 各自证真 / 借原反例 / simp 化成 True 都拦下。"""
        audit = ('namespace Audit.A1\ndef claim_1 : Prop := ∀ n : ℕ, n < 10\ndef claim_2 : Prop := ∃ n : ℕ, n = 3\n'
                 'def claim_4 : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ x ^ 2 + 1\n'
                 'theorem refute_claim_1 : ¬ claim_1 := fun h => absurd (h 10) (by norm_num)\nend Audit.A1\n')
        f1 = '∀ m : ℕ, m < 10 ∧ True'
        cases = [
            ('OkManual', 'claim_1', f1, '⟨fun h m => ⟨h m, trivial⟩, fun h n => (h n).1⟩', True),
            ('OkSimpRewrite', 'claim_1', f1, 'by simp [Audit.A1.claim_1, B]', True),
            ('OkLinarith', 'claim_4', '∀ y : ℝ, y ≥ 0 → y ≤ 1 + y ^ 2',
             'by\n  unfold Audit.A1.claim_4 B\n  constructor\n  · intro h y hy; have := h y hy; linarith\n'
             '  · intro h x hx; have := h x hx; linarith', True),
            ('BadIffOfFalse', 'claim_1', f1, 'iff_of_false (fun h => absurd (h 10) (by norm_num)) (fun h => absurd (h 10).1 (by norm_num))', False),
            ('BadLeak', 'claim_1', f1, 'iff_of_false Audit.A1.refute_claim_1 (fun h => absurd (h 10).1 (by norm_num))', False),
            ('BadUnfold', 'claim_1', f1, 'by\n  unfold Audit.A1.claim_1 B\n  exact ⟨fun h => absurd (h 10) (by norm_num), fun h => absurd (h 10).1 (by norm_num)⟩', False),
            ('BadSimpTrue', 'claim_2', '∃ m : ℕ, m = 4', 'by simp [Audit.A1.claim_2, B]', False),
            ('BadBothTrue', 'claim_2', '∃ m : ℕ, m = 4', '⟨fun _ => ⟨4, rfl⟩, fun _ => ⟨3, rfl⟩⟩', False),
        ]
        # 共享子项只有 36 层，展开成树会访问数百亿次。查完左侧的大项后仍要识别右侧的空洞证明。
        shared = """
open Lean in
run_meta do
  let a := mkConst `Audit.A1.claim_1
  let b := mkConst `Audit.A1.claim_2
  let mut tree := mkConst ``True
  for _ in [:36] do
    tree := mkApp2 (mkConst ``And) tree tree
  let scan := _DeskEquivCheck.hasTruthCollapse a b
  unless (scan tree).isNone do throwError "unexpected collapse"
  let bad := mkLambda `h .default (mkApp2 (mkConst ``Iff) a (mkConst ``False)) (mkBVar 0)
  unless scan (mkApp tree bad) == some "collapse_binder" do throwError "missing collapse"
  logInfo "DESK_SHARED_CHECK_DONE"
"""
        src = 'import Mathlib\n\n' + lean_check._EQUIV_META_PRELUDE + '\n\n' + audit + shared
        marks = {}
        for k, cl, b, pf, _ in cases:
            src += f'\nnamespace Sub.{k}\ndef B : Prop := {b}\ntheorem solution : Audit.A1.{cl} ↔ B :=\n  {pf}\nend Sub.{k}\n'
            marks[k] = src.count('\n') + 1
            src += f'run_meta _DeskEquivCheck.checkNonVacuousEquiv `Sub.{k} `Sub.{k}.solution\n'
        probe = lean_check.LEAN / 'EquivProbeTest.lean'
        probe.write_text(src, encoding='utf-8')
        try:
            out = subprocess.run(['lake', 'env', 'lean', probe.name], cwd=lean_check.LEAN, capture_output=True,
                                 text=True, timeout=1800).stdout
        finally:
            probe.unlink(missing_ok=True)
        self.assertIn('DESK_SHARED_CHECK_DONE', out, out[:2000])
        bad = {int(m.group(1)) for m in re.finditer(r':(\d+):\d+: error', out)}
        self.assertFalse(bad - set(marks.values()), out[:2000])        # 证明本身都编译通过，只有检查行报错
        for k, _, _, _, ok in cases:
            self.assertEqual(marks[k] not in bad, ok, (k, out[:2000]))


class VacuousEquiv(unittest.TestCase):
    """旧等价证明按非空洞规则补查：借原反例的记录时立刻作废，Lean 查出空洞的作废，查过没问题的记 nv；作废后回到等价队列。"""

    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.root = Path(self.td.name)
        (self.root / 'Sub').mkdir()
        self.p = mock.patch.object(lean_check, 'LEAN', self.root)
        self.p.start()
        e = lambda other, m: dict(other=other, user='desk-ai', issue=10, module=m, at='2026-12-01T00:00:00Z')
        self.s = dict(
            forms={'A10': dict(id='A10', user='alice', issue=10), 'A10s1': dict(id='A10s1', user='desk-ai', issue=10, second_of='A10.claim_1'),
                   'A10s2': dict(id='A10s2', user='desk-ai', issue=10, second_of='A10.claim_2')},
            claims={'A10.claim_1': dict(id='A10.claim_1', form='A10', user='alice', status='refuted', result=dict(issue=11),
                                        equiv=[e('A10s1.claim_1', 'Sub.S10s1')], ai_equiv=dict(tries=1), ai_differ=dict(tries=0)),
                    'A10s1.claim_1': dict(id='A10s1.claim_1', form='A10s1', user='desk-ai', status='second', equiv=[e('A10.claim_1', 'Sub.S10s1')]),
                    'A10.claim_2': dict(id='A10.claim_2', form='A10', user='alice', status='refuted', result=dict(issue=12),
                                        equiv=[e('A10s2.claim_1', 'Sub.S10s2')]),
                    'A10s2.claim_1': dict(id='A10s2.claim_1', form='A10s2', user='desk-ai', status='second', equiv=[e('A10.claim_2', 'Sub.S10s2')])})

    def tearDown(self):
        self.p.stop()
        self.td.cleanup()

    def test_static_leak_is_revoked_on_record_and_requeued(self):
        (self.root / 'Sub/S10s1.lean').write_text('theorem solution : A ↔ B := iff_of_false Audit.A10.refute_claim_1 h\n', encoding='utf-8')
        (self.root / 'Sub/S10s2.lean').write_text('theorem solution : A ↔ B := ⟨fun h => h, fun h => h⟩\n', encoding='utf-8')
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s1', 'Sub.S10s2'])
        notes = lean_desk.vet_equivs_static(self.s)
        c, b = self.s['claims']['A10.claim_1'], self.s['claims']['A10s1.claim_1']
        self.assertEqual((c['equiv'], b['equiv']), ([], []))
        self.assertEqual(c['vacuous_equiv'][0]['module'], 'Sub.S10s1')
        self.assertNotIn('ai_equiv', c)                                  # 重新排进等价队列
        self.assertEqual([n[0] for n in notes], [11])                    # 只给原形式化写进度，第二版不写
        self.assertIn('空洞', notes[0][1])
        self.assertFalse(ci.equivalent(c, self.s['claims']))
        self.assertTrue(ci.equivalent(self.s['claims']['A10.claim_2'], self.s['claims']))   # 没借反例的不动
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s2'])

    def test_participant_equiv_without_module_is_audited_and_its_author_told(self):
        # 参与者用 equiv 交的等价以前没记 module（证明在 Sub.S<issue>）：照样补查、作废，第二版作者收到通知
        e = lambda other: dict(other=other, user='bob', issue=77, at='2026-12-15T09:00:00Z')
        self.s['forms']['A10s3'] = dict(id='A10s3', user='bob', issue=70, second_of='A10.claim_3', at='2026-12-15T08:00:00Z')
        self.s['forms']['A10']['at'] = '2026-12-15T07:00:00Z'   # 交一份审一份之后交的，不在清仓批次里
        self.s['claims']['A10.claim_3'] = dict(id='A10.claim_3', form='A10', user='alice', status='refuted', result=dict(issue=13),
                                               equiv=[e('A10s3.claim_1')])
        self.s['claims']['A10s3.claim_1'] = dict(id='A10s3.claim_1', form='A10s3', user='bob', status='second', equiv=[e('A10.claim_3')])
        (self.root / 'Sub/S77.lean').write_text('theorem solution : A ↔ B := iff_of_false Audit.A10.refute_claim_3 h\n', encoding='utf-8')
        self.assertIn('Sub.S77', lean_desk.unvetted_equivs(self.s))
        notes = {n[0]: n[1] for n in lean_desk.vet_equivs_static(self.s)}
        c = self.s['claims']['A10.claim_3']
        self.assertEqual((c['equiv'], self.s['claims']['A10s3.claim_1']['equiv']), ([], []))
        self.assertTrue(c['vacuous_equiv'][0]['revoked_at'])
        self.assertIn('之前有人给', notes[13])              # 原形式化：不是审计台 AI 证的
        self.assertIn('重新交 `equiv`', notes[13])          # 不在清仓批次：等参与者重交，不说 AI 会重证
        self.assertIn('复核分暂时撤回', notes[70])          # 第二版作者也知道
        self.assertIn('equiv A10.claim_3 A10s3.claim_1', notes[70])
        self.assertIn('A10s3', self.s['forms'])             # 第二版本身不删
        self.assertNotIn('Sub.S77', lean_desk.unvetted_equivs(self.s))

    def test_revoked_equiv_on_a_frozen_claim_keeps_it_frozen_and_says_so(self):
        c = self.s['claims']['A10.claim_1']
        c['status'] = 'frozen'
        notes = lean_desk.revoke_equiv(self.s, 'Sub.S10s1', '空洞等价：iff_of_false')
        self.assertEqual(c['status'], 'frozen')
        self.assertIn('冻结不变', notes[0][1])
        self.assertNotIn('裁判', notes[0][1])

    def test_helper_named_like_attached_proof_is_not_a_leak(self):
        self.assertEqual(lean_check.equiv_guard_problems('theorem prove_claim_1 : True := trivial\n'), [])
        self.assertTrue(lean_check.equiv_guard_problems('exact Audit.A10.prove_claim_1'))

    def test_lean_audit_result_revokes_or_marks_vetted(self):
        notes = lean_desk.apply_ai(self.s, dict(kind='equiv_audit', results={'Sub.S10s1': '空洞等价：iff_of_false', 'Sub.S10s2': None}))
        self.assertEqual(self.s['claims']['A10.claim_1']['equiv'], [])
        self.assertTrue(all(e['nv'] for k in ('A10.claim_2', 'A10s2.claim_1') for e in self.s['claims'][k]['equiv']))
        self.assertEqual(lean_desk.unvetted_equivs(self.s), [])
        self.assertEqual(len(notes), 1)

    def test_audit_equivs_maps_errors_to_modules_and_skips_when_inconclusive(self):
        for m in ('S10s1', 'S10s2', 'S10s3'):
            (self.root / f'Sub/{m}.lean').write_text('theorem solution : A ↔ B := x\n', encoding='utf-8')
            olean = self.root / '.lake/build/lib/lean/Sub' / f'{m}.olean'
            olean.parent.mkdir(parents=True, exist_ok=True)
            olean.write_text('')
        mods = ['Sub.S10s1', 'Sub.S10s2', 'Sub.S10s3']

        def fake(errors, done=True):
            def run(args, seconds):
                if args[:2] == ['lake', 'build']:
                    return 0, '', False
                text = (self.root / args[-1]).read_text(encoding='utf-8').splitlines()
                at = lambda m: next(i for i, l in enumerate(text, 1) if f'`{m} ' in l)
                log = ''.join(f'.check/equiv_audit.lean:{at(m)}:0: error: {e}\n' for m, e in errors.items())
                return (1 if errors else 0), log + ('DESK_EQUIV_AUDIT_DONE\n' if done else ''), False
            return run
        with mock.patch.object(lean_check, '_run', fake({'Sub.S10s1': '空洞等价（正向未用到前提）',
                                                          'Sub.S10s3': '(deterministic) timeout at whnf, maximum number of heartbeats'})):
            r = lean_check.audit_equivs(mods)
        self.assertEqual(r, ({'Sub.S10s1': '空洞等价（正向未用到前提）', 'Sub.S10s2': None}, ['Sub.S10s3']))   # 心跳超时不算空洞
        with mock.patch.object(lean_check, '_run', fake({}, done=False)):          # 中途崩了：一个都不当成没问题
            self.assertEqual(lean_check.audit_equivs(mods), ({}, mods))
        with mock.patch.object(lean_check, '_run', lambda a, t: (1, 'x.lean:1:0: error: unknown module\nDESK_EQUIV_AUDIT_DONE\n', False)):
            self.assertEqual(lean_check.audit_equivs(mods), ({}, mods))           # 导入失败：不下结论

    def test_unsure_modules_move_back_then_get_reproved(self):
        lean_desk.apply_ai(self.s, dict(kind='equiv_audit', results={}, unsure=['Sub.S10s1']))
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s2', 'Sub.S10s1'])     # 查不成的往后排
        for _ in range(lean_desk.EQUIV_AUDIT_TRIES - 1):
            notes = lean_desk.apply_ai(self.s, dict(kind='equiv_audit', results={}, unsure=['Sub.S10s1']))
        c = self.s['claims']['A10.claim_1']
        self.assertFalse(ci.equivalent(c, self.s['claims']))                                # 一直没过检查器：不算确认
        self.assertNotIn('ai_equiv', c)                                                     # 回到等价队列重新证
        self.assertIn('没能按现在的规则查完', notes[0][1])

    def test_infrastructure_failures_cannot_revoke_a_public_proof(self):
        import ai_desk
        mod = 'Sub.S10s1'
        (self.root / 'Sub/S10s1.lean').write_text('theorem solution : A ↔ B := Iff.rfl\n')
        c = self.s['claims']['A10.claim_1']
        edge = c['equiv'][0]
        edge['nv_tries'] = lean_desk.EQUIV_AUDIT_TRIES - 1
        for result in [(127, 'env: lake: No such file or directory', False),
                       (1, 'no default toolchain', False), (-1, '', True), (1, 'cache download failed', False),
                       FileNotFoundError('lake')]:
            with self.subTest(result=result), mock.patch.object(lean_check, '_run', side_effect=[result]):
                receipt = ai_desk.equiv_audit([mod])
                self.assertEqual((receipt['results'], receipt['unsure'], receipt['deferred']), ({}, [], [mod]))
                self.assertFalse(lean_desk.apply_ai(self.s, receipt))
                self.assertEqual(edge['nv_tries'], lean_desk.EQUIV_AUDIT_TRIES - 1)
                self.assertTrue(ci.equivalent(c, self.s['claims']))
                self.assertNotIn('nv', edge)
        obj = self.root / '.lake/build/lib/lean/Sub/S10s1.olean'
        obj.parent.mkdir(parents=True)
        obj.touch()
        # 编译失败时不能拿旧缓存冒充通过，也不能把依赖出错记到这份证明上。
        with mock.patch.object(lean_check, '_run', side_effect=[(1, 'cache download failed', False)]):
            self.assertEqual(ai_desk.equiv_audit([mod])['deferred'], [mod])
        with mock.patch.object(lean_check, '_run', side_effect=[(1, 'Sub/S10s1.lean:3:0: error: type mismatch', False)]):
            self.assertEqual(ai_desk.equiv_audit([mod])['unsure'], [mod])
        with mock.patch.object(lean_check, '_run', return_value=(0, '', False)):
            self.assertEqual(ai_desk.equiv_audit([mod])['deferred'], [mod])  # 检查器没跑完
        lean_desk.apply_equiv_audit(self.s, dict(results={mod: None}))
        lean_desk.apply_equiv_audit(self.s, dict(unsure=[mod]))
        self.assertTrue(edge['nv'])
        self.assertNotIn('nv_tries', edge)

    def test_old_equivalences_are_audited_before_new_ones(self):
        self.s['claims']['A10.claim_1']['equiv'][0]['at'] = '2026-12-15T00:00:00Z'
        self.s['claims']['A10s1.claim_1']['equiv'][0]['at'] = '2026-12-15T00:00:00Z'
        for k in ('A10.claim_2', 'A10s2.claim_1'):
            self.s['claims'][k]['equiv'][0].pop('at')
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s2', 'Sub.S10s1'])


class JudgeChecked(unittest.TestCase):
    def test_judge_on_checked_claim_backfills_without_unpublishing_or_overriding(self):
        s = dict(forms={'A1': dict(id='A1', user='a', issue=1), 'A1s1': dict(id='A1s1', user='desk-ai', issue=1, second_of='A1.claim_1')},
                 claims={'A1.claim_1': dict(id='A1.claim_1', form='A1', user='a', status='refuted', result=dict(issue=2),
                                            equiv=[dict(other='A1s1.claim_1', user='desk-ai')], checked=dict(user='m', at='2026-12-01T00:00:00Z'),
                                            severity='实质性'),
                         'A1s1.claim_1': dict(id='A1s1.claim_1', form='A1s1', user='desk-ai', status='second', equiv=[])})
        v = dict(kind='judge', claim='A1.claim_1', severity='笔误', agree=True, reasons=[dict(provider='test', model='test', severity='笔误')], recompute=dict(ok=False), version=dict(ok=True))
        with mock.patch.object(lean_desk, 'confirmed', lambda c, s: True):
            notes = lean_desk.apply_ai(s, v)
        c = s['claims']['A1.claim_1']
        self.assertEqual(c['severity'], '实质性')
        self.assertEqual(c['judge']['severity'], '笔误')
        self.assertNotIn('不进问题页', notes[0][1])
        self.assertIn('公示状态不变', notes[0][1])
        self.assertTrue(ci.published(c, s['claims']))


if __name__ == '__main__':
    unittest.main()


class LeanAttachment(unittest.TestCase):
    """GitHub 不收 .lean 附件：认 .lean.txt / .lean.json，附件优先于示例代码块，不把 JSON 附件当 Lean。"""
    def test_picks_lean_attachment(self):
        body = ('[m.json](https://github.com/user-attachments/files/8/m.json)\n'
                '[c.lean.txt](https://github.com/user-attachments/files/9/c.lean.txt)\n'
                '```lean\nimport Mathlib\n```\n')
        self.assertEqual(lean_desk.lean_text(body, 'u', lambda u: u), 'https://github.com/user-attachments/files/9/c.lean.txt')
        body2 = body.replace('c.lean.txt', 'c.lean.json')
        self.assertTrue(lean_desk.lean_text(body2, 'u', lambda u: u).endswith('c.lean.json'))
        self.assertEqual(lean_desk.lean_text('[m.json](https://github.com/user-attachments/files/8/m.json)\n```lean\nX\n```', 'u', lambda u: 'no'), 'X')


class Notify(unittest.TestCase):
    def test_human_problem_notifies_formaliser_once(self):
        s = dict(forms={'A1': dict(id='A1', user='wang', issue=10, paper='p')},
                 claims={'A1.claim_1': dict(id='A1.claim_1', form='A1', status='disputed',
                                            reviews=[dict(user='geng', issue=20, verdict='problem', note='只查了有限范围', at='t1')]),
                         'A1.claim_2': dict(id='A1.claim_2', form='A1', status='disputed',
                                            reviews=[dict(user='desk-ai', issue=10, verdict='problem', note='x', at='t1')]),
                         'A1.claim_3': dict(id='A1.claim_3', form='A1', status='frozen', reviews=[])})
        notes = lean_desk.notify(s)
        self.assertEqual(len(notes), 1)
        issue, text = notes[0]
        self.assertEqual(issue, 10)
        self.assertNotIn('@', text)   # 不 @ 人：@ 会发邮件，参与者靠 mine 看待办
        self.assertIn('A1.claim_1', text)
        self.assertNotIn('A1.claim_2', text)          # 审计台 AI 的审核已经评论过
        self.assertEqual(lean_desk.notify(s), [])     # 同一次判定只通知一次
        s['claims']['A1.claim_1']['reviews'].append(dict(user='zhang', issue=30, verdict='problem', note='y', at='t2'))
        self.assertEqual(len(lean_desk.notify(s)), 1)  # 新的判定再通知


SECOND = '```lean\nimport Mathlib\n\ndef claim_1 : Prop := ∀ m : ℕ, m * m < 10\n```'
SECOND_OTHER = '```lean\nimport Mathlib\n\ndef claim_1 : Prop := ∀ k : ℕ, k ^ 2 < 10\n```'
COPIED = '```lean\nimport Mathlib\n\n-- 照抄\ndef claim_1 : Prop :=\n  ∀ n : ℕ, n ^ 2 < 10\n```'
PROOF = '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```'


class PeerSecond(FlowBase):
    """交一份审一份：第二版派给别的参与者盲写，等价由参与者证，审计台 AI 不再写第二版。"""

    def refuted(self):
        """alice 交形式化，AI 审核冻结，alice 证伪 claim_2：这条要第二版。"""
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_1=dict(OK_REVIEW), claim_2=dict(OK_REVIEW)), 'x', 11)
        self.act('refute A10.claim_2', PROOF, 'alice', 12)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'refuted')

    def test_external_cleanup_only_removes_old_ai_work_from_background_jobs(self):
        import ai_desk
        self.refuted()
        s = lean_desk.state()
        cid = 'A10.claim_2'
        c = s['claims'][cid]
        s['forms']['A10']['at'] = '2026-01-01T00:00:00Z'
        c['result']['at'] = '2026-01-01T01:00:00Z'
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2026-12-15T00:00:00Z'), \
                mock.patch.dict(os.environ, DESK_AI_LIMITS='legacy=0,second=20'):
            self.assertIn(c, lean_desk.active_second_claims(s))
            self.assertIn(c, ai_desk.todo(s, dict(legacy=1))[1])
            self.assertNotIn(c, ai_desk.todo(s)[1])
            c['result']['at'] = lean_desk.LEGACY_HANDOFF
            self.assertIn(c, ai_desk.todo(s)[1])  # 旧论文今天才交的新证明、反例也保留兜底
            c['result']['at'] = '2026-01-01T01:00:00Z'
            self.assertEqual(ai_desk.plan(s=s)['counts']['second'], 0)
            self.assertEqual(lean_desk._ai_backlog(s)['second'], 0)
            c['ai_second'] = dict(tries=3)
            lean_desk.revive_stale(s, mcp_enabled=True)
            self.assertEqual(c['ai_second'], dict(tries=3))
            s['forms']['A10s2'] = dict(id='A10s2', user=lean_desk.AI_USER, issue=21, second_of=cid)
            self.assertNotIn(c, ai_desk.todo(s)[1])
            self.assertEqual(lean_desk._ai_backlog(s)['equiv'], 0)
            c['ai_equiv'] = dict(tries=3)
            self.assertNotIn(c, ai_desk.todo(s)[5])
            self.assertIn(c, ai_desk.todo(s, dict(legacy=1))[5])
            s['forms']['A10s2'].update(user='bob', at='2026-01-01T00:00:00Z')
            self.assertIn(c, ai_desk.todo(s)[5])  # 参与者交的第二版仍判分歧
            c.pop('ai_equiv')
            self.assertIn(c, ai_desk.todo(s)[1])
            self.assertEqual(ai_desk.plan(s=s)['counts']['second'], 1)

    @mock.patch.dict(os.environ, DESK_AI_LIMITS='legacy=0,second=20,legacy_claims=A10.claim_2')
    def test_legacy_batch_exact_selection_and_writeback_lease(self):
        import ai_desk
        self.refuted()
        s = lean_desk.state()
        cid = 'A10.claim_2'
        c = s['claims'][cid]
        c['result']['at'] = s['forms']['A10']['at'] = '1999-01-01T00:00:00Z'
        lean_desk.save_state(s)
        limits = ai_desk.resolve_limits(dict(second=2), s=s)
        self.assertEqual(limits['second'], 2)
        self.assertEqual(ai_desk.plan(s=s)['counts']['second'], 1)
        self.assertEqual(lean_desk._ai_backlog(s, limits)['second'], 1)
        for raw in ('A10.claim_20', 'A10.claim_*', 'A10.claim_2+*', '+A10.claim_2', ''):
            self.assertEqual(ai_desk.plan(s=s, limits=dict(legacy_claims=raw))['counts']['second'], 0)
        self.assertEqual(ai_desk.todo(s, limits)[1], [c])
        with mock.patch.object(ai_desk, 'second', return_value=dict(kind='second', claim=cid, ok=False)) as worker:
            ai_desk.sweep(self.out, lane='slow', workers=1, limits=dict(hunt=0, cover=0, main=0),
                          ask=mock.Mock(), fetch=mock.Mock(), check=mock.Mock())
            worker.assert_called_once()
            self.assertEqual(worker.call_args.args[1], cid)
            self.assertEqual(json.loads((self.out / 'ai.json').read_text())['limits']['legacy_claims'], cid)
        self.out.mkdir(exist_ok=True)
        result = dict(kind='second', claim=cid, ok=False, errors=['invalid Lean'])
        (self.out / 'ai.json').write_text(json.dumps(dict(kind='batch', limits=limits, results=[result])))
        ci.save(lean_desk.DUTIES, {cid: dict(user='bob', at=ci.now(), issue=1, paper=c['paper'])})
        self.assertEqual(ai_desk.plan(s=s)['counts']['second'], 0)
        lean_desk.ai_record(self.out)
        self.assertNotIn('ai_second', self.claim(cid))
        self.assertEqual(ci.load('ai_usage.json', [])[-1]['done']['second'], 0)
        ci.save(lean_desk.DUTIES, {})
        lean_desk.ai_record(self.out)
        self.assertEqual(self.claim(cid)['ai_second']['tries'], 1)
        row = ci.load('ai_usage.json', [])[-1]
        self.assertEqual(row['legacy_claims'], [cid])
        self.assertNotIn('legacy_claims', row['limits'])
        self.assertEqual(row['limits']['legacy'], 0)
        self.assertEqual(row['done']['second'], 0)
        self.assertEqual(row['errors'], 1)
        self.assertEqual(row['backlog']['second'], 1)
        s['forms']['A10s2'] = dict(id='A10s2', user=lean_desk.AI_USER, issue=21, second_of=cid)
        self.assertEqual(lean_desk._ai_backlog(s, limits)['equiv'], 1)
        c['ai_equiv'] = dict(tries=3)
        self.assertIn(c, ai_desk.todo(s, limits)[5])
        s['forms']['A10s2']['user'] = 'bob'
        self.assertFalse(lean_desk.legacy_claims(ai_desk.resolve_limits(s=s)))

    def test_duty_second_equiv_and_peer_credit(self):
        self.refuted()
        # 自己的论文不派给自己
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'alice', 20, cmd='duty'))
        msg = self.act('duty', '', 'bob', 21, cmd='duty')
        self.assertIn('A10.claim_2', msg)
        self.assertNotIn('∀ n', msg)   # 只给原文和编号，不给原版 Lean
        self.assertEqual(ci.load(lean_desk.DUTIES, {})['A10.claim_2']['user'], 'bob')
        # 只收派给你的
        self.assertIn('没有派给你', self.act('second A10.claim_2', SECOND, 'carol', 22))
        self.assertIn('def claim_1', self.act('second A10.claim_2', '```lean\nimport Mathlib\n```', 'bob', 23))
        self.assertIn('一模一样', self.act('second A10.claim_2', COPIED, 'bob', 23))
        msg = self.act('second A10.claim_2', SECOND, 'bob', 24)
        self.assertIn('A10s2.claim_1', msg)
        self.assertIn('equiv A10.claim_2 A10s2.claim_1', msg)
        s = lean_desk.state()
        self.assertEqual((s['forms']['A10s2']['user'], s['forms']['A10s2']['second_of']), ('bob', 'A10.claim_2'))
        self.assertTrue((Path(self.tmp.name) / 'lean/Audit/A10s2.lean').exists())
        self.assertEqual(ci.load(lean_desk.DUTIES, {}), {})
        self.assertIn('已经有第二版', self.act('second A10.claim_2', SECOND, 'bob', 25))
        # 还没证等价：不确认，没有复核分
        self.assertFalse(lean_desk.confirmed(self.claim('A10.claim_2'), lean_desk.state()))
        self.assertFalse([r for r in lean_desk.credits(lean_desk.state()) if r['kind'] == 'peer'])
        # bob 证出等价：Lean 确认，bob 拿复核分（两条中的一条），alice 拿找到问题的基础分
        self.assertIn('算独立的双人形式化', self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 26))
        s = lean_desk.state()
        self.assertTrue(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        rows = {(r['user'], r['kind']): r['points'] for r in lean_desk.credits(s)}
        self.assertEqual(rows[('bob', 'peer')], 2.24)
        self.assertEqual(rows[('alice', 'problem_misprint')], ci.LEAN_POINTS['problem_misprint'])

    def test_people_who_saw_the_lean_cannot_review(self):
        self.refuted()
        self.act('prove A10.claim_1', PROOF, 'dave', 13)    # 非审计包规则下证明不要第二版；dave 看过这篇的 Lean
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'dave', 20, cmd='duty'))
        # 派给 dave 也不收（手工塞的派活）
        ci.save(lean_desk.DUTIES, {'A10.claim_2': dict(user='dave', at=ci.now(), issue=1, paper='2501.00001')})
        self.assertIn('不能当它的复核人', self.act('second A10.claim_2', SECOND, 'dave', 21))

    def test_duty_expires_and_goes_to_someone_else(self):
        self.refuted()
        ci.save(lean_desk.DUTIES, {'A10.claim_2': dict(user='bob', at='2026-01-01T00:00:00Z', issue=1, paper='2501.00001')})
        self.assertIn('没有派给你', self.act('second A10.claim_2', SECOND, 'bob', 20))
        self.assertIn('A10.claim_2', self.act('duty', '', 'carol', 21, cmd='duty'))

    def test_claim_does_not_assign_a_historical_duty(self):
        self.refuted()
        ci.save('tasks.json', [dict(id='2501.00009')])
        with mock.patch.dict(os.environ, dict(ISSUE_TITLE='claim 2501.00009', ISSUE_BODY='', ISSUE_USER='bob', ISSUE_NUMBER='30')):
            ci.claim()
        msg = (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8')
        self.assertIn('已领取', msg)
        self.assertIn('"duties": []', msg)
        self.assertFalse(ci.load(lean_desk.DUTIES, {}))

    def test_desk_ai_only_auto_equivs_peer_seconds_and_waits_before_judging(self):
        import ai_desk
        self.refuted()
        s = lean_desk.state()
        _, seconds, _, hunts, _, differs = ai_desk.todo(s)
        self.assertEqual((seconds, hunts), ([], []))   # 不再用大模型写第二版、找反例
        self.act('duty', '', 'bob', 20, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 21)
        s = lean_desk.state()
        self.assertEqual([c['id'] for c in ai_desk.todo(s)[1]], ['A10.claim_2'])   # 自动等价可以试
        e = ai_desk._run_equiv(s, 'A10.claim_2', 'A10s2', [lambda *a, **k: self.fail('不该调模型')], '',
                               lambda *a: dict(ok=False, errors=['x']))
        self.assertFalse(e['ok'])
        s['claims']['A10.claim_2']['ai_equiv'] = dict(tries=3)
        self.assertEqual(ai_desk.todo(s)[5], [])   # 宽限期内不裁判
        s['forms']['A10s2']['at'] = '2026-01-01T00:00:00Z'
        self.assertEqual([c['id'] for c in ai_desk.todo(s)[5]], ['A10.claim_2'])

    def test_equiv_between_same_persons_versions_is_refused_and_does_not_block(self):
        self.refuted()
        self.act('formalise 2501.00001', FORM, 'alice', 20)   # alice 重交一份新版
        self.assertIn('同一个人', self.act('equiv A20.claim_2 A10.claim_2', PROOF, 'mallory', 21))
        self.assertIn('A10.claim_2', self.act('duty', '', 'bob', 22, cmd='duty'))

    def test_misformal_reporter_and_lease_holder_cannot_review(self):
        self.refuted()
        s = lean_desk.state()
        s['claims']['A10.claim_1']['reports'].append(dict(user='rita', status='rejected'))
        ci.save(lean_desk.STATE, s)
        ci.save('claims.json', {'2501.00001': dict(status='claimed', user='lena', at=ci.now(), issue=3)})
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'rita', 20, cmd='duty'))
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'lena', 21, cmd='duty'))

    def test_unclear_ai_second_is_reassigned_and_overwritten(self):
        self.refuted()
        s = lean_desk.state()
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v2', skipped=[],
                                   second_of='A10.claim_2', at='2026-01-01T00:00:00Z')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER,
                                            label='Lemma 2', original='', plain='', status='second', reviews=[], equiv=[],
                                            reports=[], result=None)
        s['claims']['A10.claim_2'].update(differ=dict(outcome='unclear'), second_redone='2026-01-02T00:00:00Z',
                                          second_redos=lean_desk.SECOND_REDOS, equiv_rescued='2026-01-02T00:00:00Z')   # AI 重写满了才派人
        ci.save(lean_desk.STATE, s)
        self.assertIn('A10.claim_2', self.act('duty', '', 'bob', 20, cmd='duty'))
        self.assertIn('A10s2.claim_1', self.act('second A10.claim_2', SECOND, 'bob', 21))
        s = lean_desk.state()
        self.assertEqual(s['forms']['A10s2']['user'], 'bob')
        self.assertNotIn('differ', s['claims']['A10.claim_2'])
        for k in ('second_redone', 'second_redos', 'equiv_rescued'):     # 参与者的版本重新算：判不出时还能接着补证、重写
            self.assertNotIn(k, s['claims']['A10.claim_2'])

    def put_second(self, sid, of, user, at, body='def claim_1 : Prop := ∀ m : ℕ, m * m < 10'):
        """手工记一份第二版（文件 + 状态），像 record_second 那样存。"""
        s = lean_desk.state()
        path = lean_check.module_path(f'Audit.{sid}')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(lean_check.wrap(f'Audit.{sid}', ['Mathlib'], body), encoding='utf-8')
        s['forms'][sid] = dict(id=sid, paper='2501.00001', user=user, issue=int(sid[-1]) + 40, at=at, version='v2',
                               skipped=[], second_of=of)
        s['claims'][f'{sid}.claim_1'] = dict(id=f'{sid}.claim_1', form=sid, paper='2501.00001', user=user, label='x',
                                             original='', plain='', status='second', reviews=[], equiv=[], reports=[],
                                             result=None)
        ci.save(lean_desk.STATE, s)

    def test_second_reusing_another_claims_second_is_refused(self):
        # #4103：额度用完没写出新文件，脚本把上一条的 second.lean 当这条交了
        self.refuted()
        self.put_second('A10s1', 'A10.claim_1', 'bob', '2026-12-15T13:00:00Z')
        self.act('duty', '', 'bob', 20, cmd='duty')
        self.assertIn('同一个文件', self.act('second A10.claim_2', SECOND, 'bob', 21))
        self.assertNotIn('A10s2', lean_desk.state()['forms'])
        self.assertIn('A10s2.claim_1', self.act('second A10.claim_2', SECOND_OTHER, 'bob', 22))   # 照原文重写的照收

    def test_reused_second_already_recorded_is_dropped_and_reassigned(self):
        self.refuted()
        self.put_second('A10s1', 'A10.claim_1', 'bob', '2026-12-15T13:00:00Z')
        self.put_second('A10s2', 'A10.claim_2', 'bob', '2026-12-15T13:52:00Z')
        s = lean_desk.state()
        s['claims']['A10.claim_2']['ai_equiv'] = dict(tries=1)
        notes = lean_desk.drop_reused_seconds(s, write=True)
        self.assertEqual([n[2] for n in notes], ['A10.claim_2', 'A10s2.claim_1'])   # 原版的 issue 和第二版作者的 issue 都说一声
        self.assertEqual(notes[1][0], 42)
        self.assertIn('A10s1', s['forms'])                         # 先交的那份留着
        self.assertNotIn('A10s2', s['forms'])
        self.assertNotIn('A10s2.claim_1', s['claims'])
        self.assertFalse(lean_check.module_path('Audit.A10s2').exists())
        c = s['claims']['A10.claim_2']
        self.assertNotIn('second_redone', c)                       # 不占「只重写一次」的名额
        self.assertEqual(lean_desk.second_redos(c), 0)
        self.assertNotIn('bob', c.get('second_authors', []))       # 也不算 bob 写坏过这条
        self.assertNotIn('ai_equiv', c)
        self.assertEqual(lean_desk.drop_reused_seconds(s, write=True), [])   # 只删一次
        ci.save(lean_desk.STATE, s)
        self.assertIn('A10.claim_2', self.act('duty', '', 'carol', 30, cmd='duty'))   # 重新派人

    def test_identical_originals_may_have_identical_seconds(self):
        self.refuted()
        path = lean_check.module_path('Audit.A10')
        path.write_text(path.read_text(encoding='utf-8').replace('∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n', '∀ n : ℕ, n ^ 2 < 10'),
                        encoding='utf-8')
        self.put_second('A10s1', 'A10.claim_1', 'bob', '2026-12-15T13:00:00Z')
        self.put_second('A10s2', 'A10.claim_2', 'bob', '2026-12-15T13:52:00Z')
        s = lean_desk.state()
        self.assertEqual(lean_desk.drop_reused_seconds(s, write=True), [])
        self.assertIsNone(lean_desk.reused_second(s, 'A10.claim_2', SECOND, 'bob'))

    def test_copy_check_stops_before_set_option(self):
        orig = 'import Mathlib\n\ndef claim_1 : Prop := ∀ n : ℕ, n < n + 1\n\nset_option maxHeartbeats 400000 in\ntheorem x : True := trivial\n'
        self.assertEqual(lean_desk._claim_def(orig, 'claim_1'), ': Prop := ∀ n : ℕ, n < n + 1')

    def test_third_party_equiv_on_a_second_counts_as_seeing_the_original(self):
        self.refuted()
        self.act('duty', '', 'bob', 20, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 21)
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'eve', 22)   # eve 替 bob 证：她看过原版
        s = lean_desk.state()
        self.assertFalse(lean_desk.peer_eligible(s, s['claims']['A10.claim_1'], 'eve', {}))
        self.assertTrue(lean_desk.peer_eligible(s, s['claims']['A10.claim_1'], 'bob', {}))


ONE_SHOT_FORM = FORM.replace('def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10',
                             'def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10\n\n'
                             'theorem refute_claim_2 : ¬ claim_2 := fun h => absurd (h 4) (by norm_num)')
SECOND_1 = '```lean\nimport Mathlib\n\ndef claim_1 : Prop := ∀ m : ℕ, 2 ≤ m → ∃ q, q.Prime ∧ q ∣ m\n```'


class PeerFreeze(FlowBase):
    """PR2：陈述交上来整篇派给别人盲写，两版 Lean 证出等价就冻结；AI 只兜底（24 小时）和公示前复核证伪的命题。"""

    def test_whole_paper_duty_then_equiv_freezes_and_refutation_gets_a_gate_review(self):
        import ai_desk
        self.act('formalise 2501.00001', ONE_SHOT_FORM, 'alice', 10)
        self.assertIn('整篇派给另一位参与者', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))
        s = lean_desk.state()
        self.assertEqual(ai_desk.todo(s)[0], [])   # 刚交的不排 AI 审核
        msg = self.act('duty', '', 'bob', 11, cmd='duty')
        self.assertIn('A10.claim_1', msg)
        self.assertIn('A10.claim_2', msg)          # 整篇派
        self.act('second A10.claim_1', SECOND_1, 'bob', 12)
        self.act('second A10.claim_2', SECOND, 'bob', 13)
        self.assertEqual(self.claim('A10.claim_1')['status'], 'pending')
        self.assertIn('现在冻结了', self.act('equiv A10.claim_1 A10s1.claim_1', PROOF, 'bob', 14))
        self.assertEqual(self.claim('A10.claim_1')['status'], 'frozen')
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 15)
        c = self.claim('A10.claim_2')
        self.assertEqual(c['status'], 'refuted')     # 附带的证伪随冻结生效
        s = lean_desk.state()
        self.assertTrue(lean_desk.confirmed(c, s))
        self.assertEqual([(r['user'], r['status'], r.get('auto')) for r in c['reports']], [(lean_desk.AI_USER, 'open', True)])
        self.assertEqual([x['id'] for x in ai_desk.misformal_todo(s)], ['A10.claim_2'])
        # 两家都判一致：报告关掉，记一条 AI ok 审核，不发评论
        ok = dict(verdict='ok', checklist=OK, readback='对所有自然数 n，n 的平方小于 10。', note='一致')
        notes = lean_desk.apply_misformal(s, s['claims']['A10.claim_2'], dict(reviews=[ok, ok]))
        self.assertEqual(notes, [])
        self.assertTrue(lean_desk.ai_reviewed_ok(s['claims']['A10.claim_2']))
        self.assertEqual(lean_desk.open_gate_reviews(s), [])   # 不重复开
        self.assertEqual(sum(1 for r in s['claims']['A10.claim_2']['reports'] if r.get('auto')), 1)
        rows = {(r['user'], r['kind']) for r in lean_desk.credits(s)}
        self.assertNotIn(('bob', 'peer'), rows)  # 先等审计台清点原文
        s['forms']['A10']['coverage'] = dict(results=['Theorem 1', 'Lemma 2'], missing=[])
        self.assertIn(('bob', 'peer'), {(r['user'], r['kind']) for r in lean_desk.credits(s)})

    def test_gate_review_retires_when_both_models_say_misformalised(self):
        self.act('formalise 2501.00001', ONE_SHOT_FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 13)
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 15)
        s = lean_desk.state()
        bad = dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='原文是 n^2 < 100')
        notes = lean_desk.apply_misformal(s, s['claims']['A10.claim_2'], dict(reviews=[bad, bad]))
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'retired')
        self.assertTrue(any('公示前' in n[1] for n in notes))

    def test_ai_review_only_after_24h_without_a_second(self):
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()
        s['forms']['A10']['at'] = '2026-01-01T00:00:00Z'
        self.assertEqual([f['id'] for f in ai_desk.todo(s)[0]], ['A10'])
        s['forms']['A10s1'] = dict(id='A10s1', paper='2501.00001', user='bob', second_of='A10.claim_1', at=ci.now())
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user='bob', second_of='A10.claim_2', at=ci.now())
        self.assertEqual(ai_desk.todo(s)[0], [])   # 有人在复核就不兜底

    def test_open_duty_holds_off_the_fallback_and_due_forms_are_not_assigned(self):
        """派出去、还在租期里的复核不被 AI 兜底抢先；租期过了才兜底。已经到兜底时间的形式化不再派人。"""
        import datetime as dt
        ago = lambda h: (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=h)).strftime('%Y-%m-%dT%H:%M:%SZ')
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        duties = ci.load(lean_desk.DUTIES, {})
        self.assertTrue(duties)
        s = lean_desk.state()
        s['forms']['A10']['at'] = ago(30)
        self.assertNotIn('A10', lean_desk.review_due_forms(s))           # bob 还在写
        for d in duties.values():
            d['at'] = ago(lean_desk.DUTY_HOURS + 1)
        ci.save(lean_desk.DUTIES, duties)
        self.assertIn('A10', lean_desk.review_due_forms(s))              # 租期过了：AI 兜底
        self.assertFalse([c for c in lean_desk.duty_pool(s, {}) if c['form'] == 'A10'])   # 到期的不再派人

    def test_backlog_before_cutoff_goes_to_desk_ai(self):
        """一次性清仓：截止前交的形式化，待审的立刻 AI 审核，证伪的由 AI 写第二版、调模型证等价，不派人；
        已经派出去的复核照旧、AI 不抢。截止后交的照旧交一份审一份。"""
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()
        s['claims']['A10.claim_2'].update(status='refuted', result=dict(kind='refute', user='alice', issue=10, at=ci.now(),
                                                                          module='Sub.S10', name='refute_claim_2'))
        self.assertNotIn('A10', lean_desk.review_due_forms(s, {}))          # 截止后交的：等 24 小时
        self.assertFalse(ai_desk.llm_equiv(s, 'A10.claim_2'))
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2999-01-01T00:00:00Z'):
            c1, c2 = s['claims']['A10.claim_1'], s['claims']['A10.claim_2']
            self.assertTrue(lean_desk.legacy(s, c1))
            self.assertIn('A10', lean_desk.review_due_forms(s, {}))         # 立刻审，不等 24 小时
            self.assertFalse(lean_desk.needs_second(c1, s))                 # 待审的照老办法由 AI 审核冻结
            self.assertEqual(lean_desk.duty_pool(s, {}), [])                # 不派人
            self.assertTrue(ai_desk.llm_equiv(s, 'A10.claim_2'))
            with mock.patch.object(lean_desk, 'load_duties', lambda s=None: {}):
                forms, seconds = ai_desk.todo(s)[:2]
            self.assertEqual([f['id'] for f in forms], ['A10'])
            self.assertEqual([c['id'] for c in seconds], ['A10.claim_2'])  # AI 盲写第二版
            duty = {'A10.claim_2': dict(user='bob', at=ci.now(), issue=11, paper='2501.00001')}
            with mock.patch.object(lean_desk, 'load_duties', lambda s=None: duty):
                self.assertEqual(ai_desk.todo(s)[1], [])                    # 派出去还在租期里：AI 不抢
            o = lean_desk.claim_owners(s, {})['owners']
            self.assertEqual(o['A10.claim_1'], ['desk-ai', 'clear_review'])
            self.assertEqual(o['A10.claim_2'], ['desk-ai', 'clear_second'])
            self.assertEqual(lean_desk.claim_owners(s, duty)['owners']['A10.claim_2'], ['bob', 'duty'])

    def test_duty_on_backlog_pending_claim_stays_valid(self):
        """清仓前已经派出去的复核（待审命题）照旧有效：AI 不抢审，复核人交的第二版照收。不 mock load_duties。"""
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')                 # 截止前（清仓前）派出去的
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2999-01-01T00:00:00Z'):
            s = lean_desk.state()
            duties = lean_desk.load_duties(s)
            self.assertIn('A10.claim_1', duties)                     # 没被收回
            self.assertNotIn('A10', lean_desk.review_due_forms(s))   # 有人在写：AI 不抢
            self.assertEqual(lean_desk.claim_owners(s, duties)['owners']['A10.claim_1'], ['bob', 'duty'])
            self.act('second A10.claim_1', SECOND_1, 'bob', 12)
            self.assertIn('A10s1', lean_desk.state()['forms'])      # 第二版照收

    def test_backlog_form_waits_while_a_reviewer_is_still_writing(self):
        """清仓批次：复核人交了 claim_1 的第二版、claim_2 还在他手里：AI 不审整份（会把 claim_2 一起冻结）；
        claim_1 照旧试等价。租期过了才清仓审核。"""
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2999-01-01T00:00:00Z'):
            self.act('second A10.claim_1', SECOND_1, 'bob', 12)
            s = lean_desk.state()
            duties = lean_desk.load_duties(s)
            self.assertEqual(sorted(duties), ['A10.claim_2'])
            self.assertNotIn('A10', lean_desk.review_due_forms(s))
            self.assertIn('A10.claim_1', [c['id'] for c in ai_desk.todo(s)[1]])   # 交上来的第二版照旧试等价
            self.assertIn('A10', lean_desk.review_due_forms(s, {}, hold=False))
            self.assertNotIn('A10', lean_desk.review_due_forms(s, {}))         # 租期过了，但第二版刚交、等证等价
            s['forms']['A10s1']['at'] = '2026-01-01T00:00:00Z'
            self.assertIn('A10', lean_desk.review_due_forms(s, {}))            # 租期过了、第二版也放了 24 小时：清仓审核

    def test_cutoff_mirrors_agree(self):
        import desk
        here = Path(__file__).resolve().parent   # FlowBase 把 lean_desk.PEER_CUTOFF 挪走了：对源文件里写的值
        self.assertIn(f"PEER_CUTOFF = '{desk.PEER_CUTOFF}'", (here / 'lean_desk.py').read_text(encoding='utf-8'))
        self.assertIn(f"export const PEER_CUTOFF = '{desk.PEER_CUTOFF}'", (here.parent / 'web/src/lib/aiTodo.ts').read_text(encoding='utf-8'))
        self.assertIn(f"const LEGACY_HANDOFF = '{lean_desk.LEGACY_HANDOFF}'", (here.parent / 'web/src/lib/aiTodo.ts').read_text(encoding='utf-8'))

    def test_fallback_boundary_is_24_hours(self):
        import datetime as dt
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()
        ago = lambda h: (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=h)).strftime('%Y-%m-%dT%H:%M:%SZ')
        s['forms']['A10']['at'] = ago(23)
        self.assertNotIn('A10', lean_desk.review_due_forms(s))
        s['forms']['A10']['at'] = ago(25)
        self.assertIn('A10', lean_desk.review_due_forms(s))

    def test_differ_on_pending_claim_sends_it_back_to_the_formaliser(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_1', SECOND_1, 'bob', 12)
        s = lean_desk.state()
        c = s['claims']['A10.claim_1']
        v = dict(verdicts=[dict(equivalent=False, matches='second', difference='原文要求 n > 1'),
                           dict(equivalent=False, matches='second', difference='漏了 n > 1')])
        notes = lean_desk.apply_differ(s, c, v, 1, write=False)
        self.assertEqual(c['status'], 'disputed')
        self.assertTrue(any('disputed' in n[1] for n in notes))

    def _peer_refuted(self):
        self.act('formalise 2501.00001', ONE_SHOT_FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 13)
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 15)

    def test_gate_without_verdict_escalates_once_then_maintainer_passes_it(self):
        self._peer_refuted()
        s = lean_desk.state()
        c = s['claims']['A10.claim_2']
        self.assertFalse(any(r['kind'].startswith('problem') for r in lean_desk.credits(s)))   # 复核过了再给分
        split = [dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='a'), dict(verdict='unclear')]
        for _ in range(3):
            lean_desk.apply_misformal(s, c, dict(reviews=split))
        notes = lean_desk.open_gate_reviews(s)
        self.assertEqual(len(notes), 1)
        self.assertIn('/faithful A10.claim_2', notes[0][1])
        self.assertEqual(lean_desk.open_gate_reviews(s), [])   # 只请一次
        ci.save(lean_desk.STATE, s)
        self.act('formalise 2501.00001', '', 'boss', 10, cmd='maintain', comment='/faithful A10.claim_2')
        s = lean_desk.state()
        c = s['claims']['A10.claim_2']
        self.assertTrue(lean_desk.ai_reviewed_ok(c))
        self.assertFalse(any(r['status'] == 'open' for r in c['reports']))
        self.assertTrue(any(r['kind'].startswith('problem') for r in lean_desk.credits(s)))

    def test_human_report_is_accepted_before_the_auto_one(self):
        self._peer_refuted()
        s = lean_desk.state()
        c = s['claims']['A10.claim_2']
        c['reports'].append(dict(user='carol', issue=99, at=ci.now(), status='open'))
        bad = dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='原文是 n^2 < 100')
        lean_desk.apply_misformal(s, c, dict(reviews=[bad, bad]))
        self.assertEqual({r['user']: r['status'] for r in c['reports']}, {'carol': 'accepted', lean_desk.AI_USER: 'duplicate'})

    def test_equiv_with_another_submission_does_not_freeze(self):
        """只认派来的盲写第二版：小号原样抄一份交 formalise 再证等价，不能绕过复核冻结。"""
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()   # 小号的接力形式化：直接造一份同篇的提交，原样抄 claim_1
        s['forms']['A11'] = dict(s['forms']['A10'], id='A11', user='mallory', issue=11)
        s['claims']['A11.claim_1'] = dict(s['claims']['A10.claim_1'], id='A11.claim_1', form='A11', user='mallory', equiv=[], reviews=[])
        ci.save(lean_desk.STATE, s)
        self.act('equiv A10.claim_1 A11.claim_1', PROOF, 'mallory', 12)
        self.assertEqual(len(self.claim('A10.claim_1')['equiv']), 1)   # 等价本身记下了
        self.assertEqual(self.claim('A10.claim_1')['status'], 'pending')
        self.assertEqual(self.claim('A11.claim_1')['status'], 'pending')
        s = lean_desk.state()   # 也挤不出复核：还在派活池里
        self.assertIn('A10.claim_1', {c['id'] for c in lean_desk.duty_pool(s, {})})

    def test_pending_with_second_is_auto_equived_refereed_and_eventually_reviewed(self):
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_1', SECOND_1, 'bob', 12)
        s = lean_desk.state()
        _, seconds, _, _, _, differs = ai_desk.todo(s)
        self.assertIn('A10.claim_1', [c['id'] for c in seconds])          # 自动等价会试
        s['claims']['A10.claim_1']['ai_equiv'] = dict(tries=9)
        s['forms']['A10s1']['at'] = '2026-01-01T00:00:00Z'
        _, _, _, _, _, differs = ai_desk.todo(s)
        self.assertIn('A10.claim_1', [c['id'] for c in differs])           # 宽限期过了交裁判
        s['forms']['A10']['at'] = '2026-01-01T00:00:00Z'
        self.assertNotIn('A10', lean_desk.review_due_forms(s))              # bob 手里还有 claim_2：整份先不审
        self.assertIn('A10', lean_desk.review_due_forms(s, {}))             # 租期过了：第二版也超过 24 小时，AI 兜底审核
        self.assertIn('A10', lean_desk.review_due_forms(s, hold=False))     # 到时间了：不再派人
        self.assertEqual(lean_desk.duty_pool(s, {}), [])

    def test_superseded_pending_form_is_not_handed_out(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('formalise 2501.00001', FORM, 'alice', 11)
        s = lean_desk.state()
        self.assertEqual({c['form'] for c in lean_desk.duty_pool(s, {})}, {'A11'})

    def test_mine_shows_gate_review_not_dispute(self):
        """公示前的自动复核报告：mine 不崩、不说「有人提了异议」。有真人报告时照旧说异议。"""
        import desk
        self._peer_refuted()
        s = lean_desk.state()
        def msg():
            rows = desk.mine_rows(s, {}, 'alice')
            rows = [r for part in (rows if isinstance(rows, tuple) else (rows,)) for r in (part if isinstance(part, list) else [])]
            return ' '.join(r.get('message', '') for r in rows if r.get('claim') == 'A10.claim_2')
        self.assertIn('公示前', msg())
        s['claims']['A10.claim_2']['reports'].append(dict(user='carol', issue=99, at=ci.now(), status='open'))
        self.assertIn('异议', msg())


class DoiPapers(unittest.TestCase):
    """没有 arXiv 版本、以 DOI 收录的论文（docs/DOI_PAPERS.md）。"""
    BODY = '```json\n{"claims": [{"name": "claim_1", "label": "Eq. 3", "original": "η = 1 - ε²"}], "skipped": []}\n```'

    def test_form_meta_accepts_published_version(self):
        with mock.patch.object(ci, 'paper_version', return_value=ci.PUBLISHED):
            d = lean_desk.form_meta(self.BODY, 'u', 'doi:10.3390/photonics13010070')
        self.assertEqual(d['version'], 'published')
        with mock.patch.object(ci, 'paper_version', return_value='v3'):   # 参与者自己写的 vN 不算
            self.assertEqual(lean_desk.form_meta(self.BODY, 'u', 'doi:10.3390/photonics13010070')['version'], 'published')
        with mock.patch.object(ci, 'paper_version', return_value=ci.PUBLISHED), self.assertRaises(ValueError):
            lean_desk.form_meta(self.BODY, 'u', '2501.00001')   # arXiv 论文仍要 vN

    def test_overview_marks_physics_found_as_pilot(self):
        """物理与工程试点：问题页照常列，首页的「找到问题」不算（overview.found 带 pilot，前端跳过）。"""
        s = dict(forms={}, claims={}, models={'doi:10.1/a': '近轴近似'})
        with mock.patch.object(lean_desk, 'stages', return_value={'doi:10.1/a': 'published', '2501.00001': 'pending'}):
            ov = lean_desk.overview(s, {})
        self.assertEqual(ov['found'], [dict(paper='2501.00001', stage='pending'), dict(paper='doi:10.1/a', stage='published', pilot=True)])
        self.assertEqual(ov['stages'], dict(published=0, pending=1, early=0, total=1))   # 首页总数不算试点
        self.assertEqual(ov['problems'], ['2501.00001', 'doi:10.1/a'])   # 问题页、方向行照常算

    def test_duty_text_gives_model_not_lean(self):
        """派第二版：附上筛选时记下的建模假设（文字，不是原版的 Lean），两人从同一套假设出发。"""
        s = dict(forms={'A1': dict(version='published')}, models={'doi:10.1/a': '近轴近似；Kolmogorov 谱'})
        got = [dict(id='A1.claim_1', form='A1', paper='doi:10.1/a', label='Eq. 3'),
               dict(id='A2.claim_1', form='A1', paper='2501.00001', label='Thm 1')]
        with mock.patch.object(ci, 'pdf_of', return_value='https://x.org/a.pdf'):
            text = lean_desk.duty_text(s, got)
        first, second = [l for l in text.splitlines() if l.startswith('- ')]
        self.assertIn('近轴近似；Kolmogorov 谱', first)
        self.assertIn('不算结论', first)
        self.assertNotIn('建模假设', second)

    def test_model_note_follows_confirmed(self):
        s = dict(models={'doi:10.5277/oa160312': '几何光学近似'})
        self.assertIn('物理模型未核', lean_desk.model_note(s, 'doi:10.5277/oa160312'))
        self.assertEqual(lean_desk.model_note(s, '2501.00001'), '')


class MetaCaps(unittest.TestCase):
    """meta.json 字段长度上限：免得超长 label / skipped 塞进数据和提示词。"""

    @staticmethod
    def body(claims=None, skipped=None):
        return '```json\n' + json.dumps({'claims': claims or [], 'skipped': skipped or []}) + '\n```'

    def test_label_and_skipped_lengths_are_capped(self):
        claim = lambda label: [{'name': 'claim_1', 'label': label, 'original': 'x'}]
        self.assertEqual(lean_desk.form_meta(self.body(claim('T' * lean_check.MAX_LABEL_CHARS)), 'u')['claims'][0]['label'],
                         'T' * lean_check.MAX_LABEL_CHARS)
        with self.assertRaisesRegex(ValueError, 'label 太长'):
            lean_desk.form_meta(self.body(claim('T' * (lean_check.MAX_LABEL_CHARS + 1))), 'u')
        many = [{'label': 'L', 'why': 'w'} for _ in range(lean_check.MAX_SKIPPED_ITEMS + 1)]
        with self.assertRaisesRegex(ValueError, 'skipped 最多'):
            lean_desk.form_meta(self.body(skipped=many), 'u')
        with self.assertRaisesRegex(ValueError, 'why 太长'):
            lean_desk.form_meta(self.body(skipped=[{'label': 'L', 'why': 'w' * (lean_check.MAX_SKIPPED_WHY + 1)}]), 'u')
        self.assertTrue(lean_desk.form_meta(self.body(skipped=[{'label': 'L', 'why': 'w' * lean_check.MAX_SKIPPED_WHY}]), 'u')['skipped'])

    def test_existing_longest_label_still_fits(self):
        """线上最长的 label 是 228 字（A1674 的 skipped），上限要放得下。"""
        self.assertTrue(lean_desk.form_meta(self.body(skipped=[{'label': 'L' * 228, 'why': 'w'}]), 'u')['skipped'])


class Digest(FlowBase):
    def record_after(self, edit):
        env = dict(ISSUE_TITLE='formalise 2501.00001', ISSUE_BODY=FORM, ISSUE_USER='alice', ISSUE_NUMBER='10', COMMENT='')
        with mock.patch.dict(os.environ, env):
            lean_desk.check(self.out)
            f = Path(self.out) / 'verdict.json'
            v = json.loads(f.read_text(encoding='utf-8'))
            self.assertTrue(v['ok'], v)
            edit(v)
            f.write_text(json.dumps(v), encoding='utf-8')
            lean_desk.record(self.out)
        return 'A10' in lean_desk.state()['forms']

    def test_verdict_from_old_code_is_still_recorded(self):
        """上线那一刻排队中的 formalise：verdict 是旧代码写的，没有 meta_sha256，照样记录。"""
        self.assertTrue(self.record_after(lambda v: v.pop('meta_sha256')))

    def test_meta_hash_mismatch_is_rejected(self):
        self.assertFalse(self.record_after(lambda v: v.update(meta_sha256='0' * 64)))

    def test_meta_hash_ignores_line_endings(self):
        self.assertEqual(lean_desk.meta_digest('{\r\n}'), lean_desk.meta_digest('{\n}'))
        self.assertNotEqual(lean_desk.meta_digest('{}'), lean_desk.meta_digest('{"a":1}'))
