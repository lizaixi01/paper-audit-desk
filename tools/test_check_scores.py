import unittest
from copy import deepcopy
from datetime import date

import check_scores


class ScoreCheckTest(unittest.TestCase):
    def setUp(self):
        # 北京时间周日反例通过，周一零点两版证出等价。
        self.lean = {'claims': {
            'a': {'user': 'amy', 'result': {'at': '2026-12-13T15:59:59Z'},
                  'equiv': [{'other': 'b', 'at': '2026-12-13T16:00:00Z'}]},
            'b': {'user': 'bob', 'form': 'v2', 'status': 'second',
                  'equiv': [{'other': 'a', 'at': '2026-12-13T16:00:00Z'}]},
        }, 'forms': {'v2': {'second_of': 'a'}}}
        self.credits = [
            {'user': 'amy', 'kind': 'problem', 'ref': 'a', 'points': 30},
            {'user': 'bob', 'kind': 'peer', 'ref': 'b', 'points': 10},
            {'user': 'amy', 'kind': 'refute', 'points': 50, 'source': 'AI4math'},
        ]
        self.board = [{'user': 'amy', 'points': 30}, {'user': 'bob', 'points': 10}, {'user': 'cat', 'points': 0}]
        self.daily = {'users': {'amy': {'2026-12-14': 30}, 'bob': {'2026-12-14': 10}}}
        self.bulletin = {'activity': deepcopy(self.daily)}

    def check(self, today=date(2026, 12, 17)):
        return check_scores.check(self.lean, self.credits, self.board, self.daily, self.bulletin, today)

    def test_counts_only_earned_credits_in_the_current_week(self):
        self.assertEqual(self.check()['weekly'], {'amy': 30, 'bob': 10})
        self.assertEqual(self.check(date(2026, 12, 21))['weekly'], {})

    def test_stale_week_despite_correct_total_and_matching_bulletin(self):
        for record in [self.daily, self.bulletin['activity']]:
            record['users']['amy'] = {'2026-12-13': 30}
        with self.assertRaisesRegex(ValueError, 'amy.*每日得分'):
            self.check()

    def test_missing_peer_or_swapped_accounts_cannot_pass(self):
        users = self.bulletin['activity']['users']
        del users['bob']
        with self.assertRaisesRegex(ValueError, 'bob.*公告栏'):
            self.check()
        users['amy'], users['bob'] = {'2026-12-14': 10}, {'2026-12-14': 30}
        with self.assertRaisesRegex(ValueError, 'amy.*公告栏'):
            self.check()

    def test_last_week_must_also_match_when_this_week_is_empty(self):
        self.bulletin['activity']['users'] = {}
        with self.assertRaisesRegex(ValueError, '公告栏'):
            self.check(date(2026, 12, 21))

    def test_new_kind_or_undated_peer_cannot_fall_back_to_launch_day(self):
        for kind in ('peer', 'new_kind'):
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'bob.*' + kind):
                self.credits[1]['kind'] = kind
                self.lean['claims']['b']['equiv'] = []
                self.check()

    def test_total_mismatch(self):
        self.board[1]['points'] = 9
        with self.assertRaisesRegex(ValueError, 'bob.*总分'):
            self.check()

    def test_problem_needs_review_time_even_if_counterexample_has_a_date(self):
        del self.lean['claims']['a']['equiv'][0]['at']
        with self.assertRaisesRegex(ValueError, 'amy.*problem'):
            self.check()
