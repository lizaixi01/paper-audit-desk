import sys
import unittest
from pathlib import Path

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
        records = [{'paper': 'p', 'kind': 'proved', 'at': '2026-11-15 17:00'},
                   {'paper': 'p', 'kind': 'proved', 'at': '2026-11-16 01:00'}]
        got = activity.aggregate(issues, lean, credits, records)
        self.assertEqual(got, {
            'a': {'2026-11-16': 7, '2026-12-08': 5, '2026-12-10': 5},
            'b': {'2026-12-10': 24},
            'c': {'2026-12-11': 12},
        })
        # 全年合计等于计分明细的总分
        self.assertEqual(sum(sum(d.values()) for d in got.values()), sum(c['points'] for c in credits))


if __name__ == '__main__':
    unittest.main()
