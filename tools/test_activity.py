import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import activity  # noqa: E402


class AggregateTest(unittest.TestCase):
    def test_only_finished_lean_counts(self):
        issues = [
            {'number': 1, 'title': 'claim 2501.01234', 'user': {'login': 'a'}, 'created_at': '2026-12-09T15:59:00Z'},
            {'number': 2, 'title': 'claim 2501.05555', 'user': {'login': 'a'}, 'created_at': '2026-12-09T15:00:00Z'},  # 没做出形式化：不算
            {'number': 3, 'title': 'submit 2501.05555', 'user': {'login': 'a'}, 'created_at': '2026-12-09T15:00:00Z'},  # Python：不算
            {'number': 9, 'title': 'equiv A1.claim_1 A2.claim_1', 'user': {'login': 'b'}, 'created_at': '2026-12-10T17:00:00Z'},
        ]
        lean = {
            'forms': {'A1': {'id': 'A1', 'user': 'a', 'paper': '2501.01234v2', 'issue': 4, 'at': '2026-12-09T16:30:00Z'},
                      'A7': {'id': 'A7', 'user': 'a', 'paper': '2501.07777', 'issue': 7, 'at': '2026-12-09T16:30:00Z'}},  # 没冻结：不算
            'claims': {
                'A1.claim_1': {'form': 'A1', 'status': 'proved', 'reviews': [{'user': 'b', 'issue': 5, 'verdict': 'ok', 'at': '2026-12-10T17:00:00Z'}],
                               'result': {'user': 'b', 'issue': 6, 'at': '2026-12-10T02:00:00Z'},
                               'equiv': [{'user': 'b', 'issue': 9, 'other': 'A2.claim_1'}]},
                'A1.claim_2': {'form': 'A1', 'status': 'pending', 'reviews': [{'user': 'b', 'issue': 5, 'verdict': 'ok', 'at': '2026-12-10T17:00:00Z'}]},  # 同一次审核
                'A7.claim_1': {'form': 'A7', 'status': 'pending', 'reviews': []},
            },
        }
        credits = [
            {'user': 'a', 'paper': '2210.00001', 'source': 'AI4math', 'kind': 'formalise', 'count': 1},
            {'user': 'a', 'paper': '2210.00001', 'source': 'AI4math', 'kind': 'prove', 'count': 2},
            {'user': 'b', 'paper': '2501.01234', 'source': 'desk', 'kind': 'review', 'count': 1},  # 和 lean.json 重复：不算
        ]
        records = [
            {'paper': '2210.00001', 'kind': 'proved', 'at': '2026-11-15 17:00'},
            {'paper': '2210.00001', 'kind': 'proved', 'at': '2026-11-16 01:00'},
        ]
        self.assertEqual(activity.aggregate(issues, lean, credits, records), {
            'a': {'2026-11-16': [1, 3], '2026-12-09': [1, 0], '2026-12-11': [0, 1]},
            'b': {'2026-12-10': [0, 1], '2026-12-11': [0, 2]},
        })


if __name__ == '__main__':
    unittest.main()
