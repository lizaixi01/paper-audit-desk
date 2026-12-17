import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import activity  # noqa: E402


class AggregateTest(unittest.TestCase):
    def test_each_credit_lands_on_the_day_it_was_earned(self):
        issues = [{'number': 9, 'created_at': '2026-12-10T17:00:00Z'}]
        lean = {'claims': {
            'A1.claim_1': {'form': 'A1', 'user': 'a', 'status': 'refuted',
                           'reviews': [{'user': 'b', 'issue': 5, 'verdict': 'ok', 'at': '2026-12-09T17:00:00Z'}],
                           'result': {'user': 'b', 'issue': 6, 'at': '2026-12-10T02:00:00Z'},
                           'equiv': [{'other': 'A2.claim_1', 'user': 'c', 'issue': 9}]},
            'A2.claim_1': {'form': 'A2', 'user': 'c', 'status': 'pending', 'reviews': [],
                           'equiv': [{'other': 'A1.claim_1', 'user': 'c', 'issue': 9}]},
        }}
        credits = [
            {'user': 'a', 'kind': 'formalise', 'ref': 'A1', 'points': 5, 'source': 'desk'},       # 冻结：12-10 北京
            {'user': 'b', 'kind': 'review', 'ref': '#5', 'points': 4, 'source': 'desk'},          # 12-10
            {'user': 'b', 'kind': 'refute', 'ref': 'A1.claim_1', 'points': 20, 'source': 'desk'}, # 证伪通过 12-10
            {'user': 'c', 'kind': 'second', 'ref': 'A1.claim_1', 'points': 10, 'source': 'desk'}, # 等价 issue 12-11
            {'user': 'c', 'kind': 'equiv', 'ref': '#9', 'points': 2, 'source': 'desk'},
            {'user': 'a', 'paper': 'p', 'kind': 'formalise', 'points': 5, 'source': 'AI4math'},
            {'user': 'a', 'paper': 'p', 'kind': 'prove', 'count': 2, 'points': 2, 'source': 'AI4math'},
            {'user': 'a', 'paper': 'q', 'kind': 'formalise', 'points': 5, 'source': 'AI4math'},  # 没记录：录入那天
        ]
        got = activity.aggregate(issues, lean, credits)
        self.assertEqual(got, {
            'a': {'2026-12-10': 5},   # AI4math 导入的三行不进热力图
            'b': {'2026-12-10': 24},
            'c': {'2026-12-11': 12},
        })
        # 全年合计等于按审计台流程得的总分
        self.assertEqual(sum(sum(d.values()) for d in got.values()), sum(c['points'] for c in credits if c['source'] == 'desk'))

    def test_missing_equiv_issues_skips_at_and_cached(self):
        lean = {'claims': {
            'A1.claim_1': {'equiv': [
                {'other': 'A2.claim_1', 'issue': 10, 'at': '2026-12-13 01:00'},
                {'other': 'A3.claim_1', 'issue': 11},
                {'other': 'A4.claim_1', 'issue': 12},
            ]},
        }}
        self.assertEqual(activity.missing_equiv_issues(lean, {'11': '2026-12-11T00:00:00Z'}), [12])
        self.assertEqual(activity.missing_equiv_issues(lean, {'11': '2026-12-11T00:00:00Z', '12': '2026-12-12T00:00:00Z'}), [])

    def test_aggregate_accepts_cached_issue_date_dict(self):
        lean = {'claims': {
            'A1.claim_1': {'form': 'A1', 'user': 'a', 'status': 'refuted',
                           'reviews': [], 'result': {'at': '2026-12-10T02:00:00Z'},
                           'equiv': [{'other': 'A2.claim_1', 'user': 'c', 'issue': 9}]},
            'A2.claim_1': {'form': 'A2', 'user': 'c', 'status': 'pending', 'reviews': [],
                           'equiv': [{'other': 'A1.claim_1', 'user': 'c', 'issue': 9}]},
        }}
        credits = [{'user': 'c', 'kind': 'equiv', 'ref': '#9', 'points': 2, 'source': 'desk'}]
        self.assertEqual(activity.aggregate({'9': '2026-12-10T17:00:00Z'}, lean, credits), {'c': {'2026-12-11': 2}})

    def test_recommend_uses_its_own_date(self):
        credits = [{'user': 'r', 'kind': 'recommend', 'ref': 'A1', 'points': 5, 'source': 'desk', 'at': '2026-12-14T17:00:00Z'}]
        self.assertEqual(activity.aggregate({}, {}, credits), {'r': {'2026-12-15': 5}})

    def test_problem_and_base_points_follow_first_valid_confirmation(self):
        # 周日证伪，周一零点复核确认。同一 issue 里的其他命题不能覆盖本条的时间。
        lean = {'claims': {
            'a': {'user': 'alice', 'result': {'at': '2026-12-13T12:00:00Z'}, 'equiv': [
                {'other': 'retired', 'at': '2026-12-13T13:00:00Z'},
                {'other': 'self', 'at': '2026-12-13T14:00:00Z'},
                {'other': 'pending', 'at': '2026-12-13T15:59:59Z'},
                {'other': 'b', 'issue': 7, 'at': '2026-12-15T00:00:00Z'},
                {'other': 'c', 'issue': 8, 'at': '2026-12-13T16:00:00Z'},
            ]},
            'retired': {'user': 'bob', 'status': 'retired'},
            'self': {'user': 'Alice', 'status': 'second'},
            'pending': {'user': 'bob', 'status': 'pending'},
            'b': {'user': 'bob', 'status': 'second'},
            'c': {'user': 'carol', 'status': 'frozen'},
            'other': {'equiv': [{'issue': 8, 'at': '2026-12-16T16:00:00Z'}]},
        }}
        for kind, total in [('problem_misprint', 5), ('problem', 30)]:
            with self.subTest(kind=kind):
                credits = [{'kind': kind, 'ref': 'a', 'user': u, 'points': pts}
                           for u, pts in [('alice', total // 5), ('solver', total * 4 // 5)]]
                self.assertEqual(activity.aggregate({}, lean, credits),
                                 {'alice': {'2026-12-14': total // 5}, 'solver': {'2026-12-14': total * 4 // 5}})

    def test_problem_never_moves_before_counterexample_or_loses_points(self):
        c = {'user': 'a', 'result': {'at': '2026-12-14T16:00:00Z'}}
        lean = {'claims': {'a': c, 'b': {'user': 'b', 'status': 'second'}}}
        credits = [{'user': 'a', 'kind': 'problem', 'ref': 'a', 'points': 30}]
        for equiv in [[], [{'other': 'b', 'issue': 8}], [{'other': 'b', 'at': '2026-12-13T10:00:00Z'}]]:
            c['equiv'] = equiv
            self.assertEqual(activity.aggregate({}, lean, credits), {'a': {'2026-12-15': 30}})

    def test_legacy_problem_uses_proof_commit_not_original_issue(self):
        lean = {'claims': {
            'a': {'user': 'a', 'result': {'at': '2026-12-12T13:50:29Z'},
                  'equiv': [{'other': 'b', 'module': 'Sub.S2568s2', 'issue': 2568}]},
            'b': {'user': 'desk-ai', 'status': 'second'},
        }}
        credits = [{'user': 'a', 'kind': 'problem_misprint', 'ref': 'a', 'points': 100}]
        self.assertEqual(activity.aggregate({'2568': '2026-12-12T13:31:00Z'}, lean, credits),
                         {'a': {'2026-12-13': 100}})

    def test_confirmation_crossing_month_boundary_in_beijing(self):
        lean = {'claims': {
            'a': {'user': 'a', 'result': {'at': '2026-11-30T15:59:59Z'},
                  'equiv': [{'other': 'b', 'at': '2026-11-30 16:00'}]},
            'b': {'user': 'b', 'status': 'second'},
        }}
        credits = [{'user': 'a', 'kind': 'problem', 'ref': 'a', 'points': 30}]
        self.assertEqual(activity.aggregate({}, lean, credits), {'a': {'2026-12-01': 30}})

    def test_peer_counts_when_the_two_versions_first_match(self):
        # 周日写完第二版，周一零点才和指定的原版证出等价。别人代证，分仍归第二版作者。
        lean = {
            'forms': {'A1s2': {'second_of': 'A1.claim_2', 'at': '2026-12-13T14:00:00Z'}},
            'claims': {'A1s2.claim_1': {'form': 'A1s2', 'user': 'bob', 'equiv': [
                {'other': 'A1.claim_1', 'issue': 7, 'at': '2026-12-13T15:59:59Z'},
                {'other': 'A1.claim_2', 'issue': 9, 'at': '2026-12-15T04:00:00Z'},
                {'other': 'A1.claim_2', 'issue': 8, 'user': 'carol', 'at': '2026-12-13T16:00:00Z'},
            ]}},
        }
        credits = [{'user': 'bob', 'kind': 'peer', 'ref': 'A1s2.claim_1', 'points': 35, 'source': 'desk'}]
        self.assertEqual(activity.aggregate({}, lean, credits), {'bob': {'2026-12-14': 35}})

    def test_peer_without_timestamp_uses_cached_equiv_issue_date(self):
        lean = {
            'forms': {'A1s2': {'second_of': 'A1.claim_2'}},
            'claims': {'A1s2.claim_1': {'form': 'A1s2', 'equiv': [{'other': 'A1.claim_2', 'issue': 8}]}},
        }
        credits = [{'user': 'bob', 'kind': 'peer', 'ref': 'A1s2.claim_1', 'points': 10, 'source': 'desk'}]
        self.assertEqual(activity.aggregate({'8': '2026-12-16T16:01:42Z'}, lean, credits), {'bob': {'2026-12-17': 10}})

    def test_main_uses_cached_issue_dates_without_network_calls(self):
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / 'lean.json').write_text(json.dumps({'claims': {
                'A1.claim_1': {'form': 'A1', 'user': 'a', 'status': 'refuted',
                               'reviews': [], 'result': {'at': '2026-12-10T02:00:00Z'},
                               'equiv': [{'other': 'A2.claim_1', 'user': 'c', 'issue': 9}]},
                'A2.claim_1': {'form': 'A2', 'user': 'c', 'status': 'pending', 'reviews': [],
                               'equiv': [{'other': 'A1.claim_1', 'user': 'c', 'issue': 9}]},
            }}), encoding='utf-8')
            (d / 'lean_credits.json').write_text(json.dumps([
                {'user': 'c', 'kind': 'equiv', 'ref': '#9', 'points': 2, 'source': 'desk'},
            ]), encoding='utf-8')
            (d / 'activity.json').write_text(json.dumps({
                'updated': '2026-12-10 12:00',
                'users': {'c': {'2026-12-11': 2}},
                'issue_dates': {'9': '2026-12-10T17:00:00Z'},
            }), encoding='utf-8')
            with mock.patch.object(activity, 'DATA', d), \
                 mock.patch.object(activity, 'fetch_issue_dates', side_effect=AssertionError('should not fetch')):
                self.assertEqual(activity.main(), 0)


if __name__ == '__main__':
    unittest.main()
