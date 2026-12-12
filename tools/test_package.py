"""审计包（2026-12-12 起）：每条命题附证明或反例，或写明 open（不超过 1/3）；覆盖全部结论才冻结。"""
import sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
import test_ai_desk as ai  # noqa: E402
import test_lean_desk as base  # noqa: E402

LEAN = '''import Mathlib

def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n

def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10

def claim_3 : Prop := ∀ n : ℕ, n + 0 = n
'''
PROVE_1 = '\ntheorem prove_claim_1 : claim_1 := by\n  intro n h\n  exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩\n'
REFUTE_2 = '\ntheorem refute_claim_2 : ¬ claim_2 := fun h => by have := h 4; omega\n'
OPEN_3 = '证明要用论文第 3 节的估计，Mathlib 没有；反例在 n ≤ 1000 内搜过，没有'


def meta(open3=OPEN_3, n=3):
    claims = [dict(name=f'claim_{i}', label=['Theorem 1', 'Lemma 2', 'Lemma 3'][i - 1], original='…') for i in range(1, n + 1)]
    if open3 is not None and n >= 3:
        claims[2]['open'] = open3
    return dict(version='v2', claims=claims)


def body(m, src):
    import json
    return '```json\n' + json.dumps(m, ensure_ascii=False) + '\n```\n```lean\n' + src + '```'


class Rule(unittest.TestCase):
    """lean_check.package_problems：CI 和 desk.py lean-check 共用。"""

    def test_every_claim_needs_proof_refutation_or_open(self):
        self.assertEqual(lean_check.package_problems(meta(), LEAN + PROVE_1 + REFUTE_2), [])
        p = lean_check.package_problems(meta(open3=None), LEAN + PROVE_1 + REFUTE_2)
        self.assertTrue(any('claim_3' in x and 'open' in x for x in p))

    def test_open_must_say_where_it_got_stuck(self):
        p = lean_check.package_problems(meta(open3='做不出'), LEAN + PROVE_1 + REFUTE_2)
        self.assertTrue(any('claim_3' in x for x in p))

    def test_at_most_a_third_open(self):
        m = meta()
        m['claims'][1]['open'] = OPEN_3
        p = lean_check.package_problems(m, LEAN + PROVE_1)
        self.assertTrue(any('1/3' in x and '2 条' in x for x in p))

    def test_all_skipped_is_not_checked(self):
        self.assertEqual(lean_check.package_problems(dict(claims=[], skipped=[dict(label='T1', why='x')]), ''), [])


class Flow(base.FlowBase):
    """提交、审核、退回的整条路，审计包规则打开；巡检借用 test_ai_desk 的 sweep。"""
    PACKAGE = True
    sweep = ai.OneShot.sweep

    def test_incomplete_package_is_rejected_before_any_ai(self):
        out = self.act('formalise 2501.00001', body(meta(open3=None), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        self.assertIn('claim_3', out)
        self.assertIn('"status": "rejected"', out)
        self.assertEqual(lean_desk.state()['forms'], {})

    def test_full_package_resolves_on_freeze_and_only_open_is_hunted(self):
        out = self.act('formalise 2501.00001', body(meta(), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        self.assertIn('"status": "ok"', out)
        s = lean_desk.state()
        self.assertTrue(s['forms']['A10']['package'])
        self.assertEqual(s['claims']['A10.claim_3']['open'], OPEN_3)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3'], missing=[])
        model = ai.Model(review={f'claim_{i}': ai.REVIEW_OK for i in (1, 2, 3)}, coverage=cov)
        res, _ = self.sweep(model, limits=dict(second=0, judge=0))
        self.assertEqual({c: self.claim(c)['status'] for c in ('A10.claim_1', 'A10.claim_2', 'A10.claim_3')},
                         {'A10.claim_1': 'proved', 'A10.claim_2': 'refuted', 'A10.claim_3': 'frozen'})
        self.assertEqual([r['claim'] for r in res['results'] if r['kind'] == 'hunt'], ['A10.claim_3'])

    def test_proof_scores_only_after_blind_second_is_equivalent(self):
        self.act('formalise 2501.00001', body(meta(), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3'], missing=[])
        model = ai.Model(review={f'claim_{i}': ai.REVIEW_OK for i in (1, 2, 3)}, coverage=cov)
        self.sweep(model, limits=dict(second=0, judge=0, hunt=0))
        s = lean_desk.state()
        self.assertEqual(self.claim('A10.claim_1')['status'], 'proved')
        self.assertNotIn('audit', [r['kind'] for r in lean_desk.credits(s)])   # 证明还没过等价：只算证完 1/3，不算审完
        # 证伪的先写第二版，证明成立的也排进去
        self.assertEqual([c['id'] for c in ai.ai_desk.todo(s)[1]], ['A10.claim_2', 'A10.claim_1'])
        res, notes = self.sweep(model, limits=dict(judge=0, hunt=0))
        self.assertEqual(sorted(r['claim'] for r in res['results'] if r['kind'] == 'second'), ['A10.claim_1', 'A10.claim_2'])
        self.assertTrue(self.claim('A10.claim_1')['equiv'])
        rows = [(r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state())]
        self.assertIn(('audit', 20), rows)                                    # 等价通过：证完 2/3，审完一篇
        self.assertTrue(any('证明现在生效' in n['text'] for n in notes))

    def test_missing_result_freezes_nothing_and_blocks_appeal(self):
        self.act('formalise 2501.00001', body(meta(), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3', 'Theorem 4'], missing=['Theorem 4'])
        model = ai.Model(review={f'claim_{i}': ai.REVIEW_OK for i in (1, 2, 3)}, coverage=cov)
        res, notes = self.sweep(model)
        st = [self.claim(f'A10.claim_{i}')['status'] for i in (1, 2, 3)]
        self.assertEqual(st, ['disputed'] * 3)
        self.assertNotIn('hunt', [r['kind'] for r in res['results']])
        msg = next(n['text'] for n in notes if n['issue'] == 10)
        self.assertIn('一条都没有冻结', msg)
        self.assertIn('Theorem 4', msg)
        self.assertIn('"incomplete": true', msg)
        out = self.act('appeal A10.claim_1', '', 'alice', 11)
        self.assertIn('覆盖不全', out)
        self.assertIn('"status": "rejected"', out)


if __name__ == '__main__':
    unittest.main()
