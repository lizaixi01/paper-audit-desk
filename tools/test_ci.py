"""审核规则的单元测试：python3 -m unittest tools/test_ci.py"""
import json, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402


def sub(user, issue, *claims):
    return dict(paper='2501.00001', user=user, issue=issue, at='2026-12-01T00:00:00Z', status='needs_check', rerun_ok=True,
                claims=[dict(label=l, status=st, severity=sev) for l, st, sev in claims])


class Rules(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def run_refresh(self, *subs):
        ci.save('submissions.json', list(subs))
        ci.save('claims.json', {})
        return ci.refresh()

    def test_labels_match_across_spellings(self):
        self.assertTrue(ci.same('Theorem 5.2', 'Thm 5.2 (proof)'))
        self.assertTrue(ci.same('Theorems 3.1 and 3.2', 'Theorem 3.2'))
        self.assertFalse(ci.same('Theorem 5.2 Case 1', 'Theorem 1'))
        self.assertFalse(ci.same('Lemma 2', 'Theorem 2'))

    def test_milder_severity_wins(self):
        self.assertEqual(ci.milder('实质性', '轻微'), '轻微')
        self.assertEqual(ci.milder('实质性', ''), '笔误')

    def test_no_fail_is_accepted(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'pass', '无')))
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 1))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_single_fail_waits_for_second_person(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')))
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('needs_check', 1))
        self.assertEqual(claims['2501.00001']['check'], ['Theorem 1'])

    def test_two_people_confirm(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Thm 1', 'fail', '轻微')))
        self.assertEqual([(s['status'], s['points']) for s in subs], [('accepted', 3), ('accepted', 3)])
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_full_paper_leaves_lone_fail_unconfirmed(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'pass', '无')),
                                        sub('c', 3, ('Theorem 1', 'pass', '无')))
        self.assertEqual((subs[0]['status'], subs[0]['points'], subs[0]['unconfirmed']), ('accepted', 1, ['Theorem 1']))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_override(self):
        a = sub('a', 1, ('Theorem 1', 'fail', '实质性'))
        a['override'] = ['Theorem 1']
        subs, _ = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 10))
        a['override'] = 'reject'
        subs, claims = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('rejected', 0))
        self.assertNotIn('2501.00001', claims)


class Hollow(unittest.TestCase):
    def test_template_and_literal_compare_are_hollow(self):
        self.assertTrue(ci.hollow("print('CHECK pass ...')"))
        self.assertTrue(ci.hollow("assert r'L^3' != r'L^2'\nprint('CHECK fail x')"))

    def test_real_arithmetic_is_not_hollow(self):
        self.assertFalse(ci.hollow("s = 1 + 2\nprint('CHECK pass', s)"))
        self.assertFalse(ci.hollow("from fractions import Fraction as F\nassert F(1, 2) * 2 == 1\nprint('CHECK pass')"))


class AiFlag(Rules):
    def test_flag_drops_all_pass_submission_and_reopens_paper(self):
        a = sub('a', 1, ('Theorem 1', 'pass', '无'))
        a['ai'] = dict(verdict='flag')
        subs, claims = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('flagged', 0))
        self.assertNotIn('2501.00001', claims)

    def test_maintainer_accept_overrides_flag(self):
        a = sub('a', 1, ('Theorem 1', 'pass', '无'))
        a.update(ai=dict(verdict='flag'), override=[])
        subs, _ = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 1))

    def test_flag_ignored_when_submission_has_fails(self):
        a = sub('a', 1, ('Theorem 1', 'fail', '轻微'))
        a['ai'] = dict(verdict='flag')
        subs, _ = self.run_refresh(a)
        self.assertEqual(subs[0]['status'], 'needs_check')


if __name__ == '__main__':
    unittest.main()
