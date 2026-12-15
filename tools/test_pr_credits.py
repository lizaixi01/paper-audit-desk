"""合并 PR 的记分、去重、失败重试及跨月归属。"""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import activity
import agents
import ci
import lean_desk
import pr_credits


REPO = 'example/desk'
START = '2026-12-01T00:00:00Z'
MERGED = '2026-12-31T16:20:00Z'


def pull(number, login='Alice', merged=MERGED, base='main', repo=REPO, kind='User'):
    return dict(number=number, merged_at=merged, updated_at=MERGED, user=dict(type=kind, login=login),
                base=dict(ref=base, repo=dict(full_name=repo)))


class PRCredits(unittest.TestCase):
    def setUp(self):
        here = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(mock.patch.object(ci, 'DATA', Path(here)))
        self.enterContext(mock.patch.dict(os.environ, GITHUB_REPOSITORY=REPO))
        self.get = self.enterContext(mock.patch.object(ci, '_get'))
        with mock.patch.object(ci, 'now', return_value=START):
            pr_credits.sync()
        self.get.assert_not_called()

    def test_only_new_merges_to_our_main_count_once(self):
        rows = [pull(1), pull(1), pull(2, merged=None), pull(3, kind='Bot'), pull(4, base='experiment'),
                pull(5, repo='other/desk'), pull(6, merged='2026-11-30T23:59:59Z'), pull(7, login='desk-ai'),
                dict(pull(8), user=None), pull(9)]
        self.get.return_value = 200, json.dumps(rows)
        pr_credits.sync()
        pr_credits.sync()
        credits = ci.load('lean_credits.json', [])
        self.assertEqual([c['ref'] for c in credits], ['#1', '#9'])
        b, = ci.board([], credits=credits)
        self.assertEqual((b['user'], b['points'], b['pr_points'], b['merged_prs']), ('Alice', 20, 20, 2))
        self.assertEqual((b['lean_points'], b['lean']), (0, {}))
        self.assertEqual(agents.board(credits), agents.board([]))
        self.assertEqual(activity.aggregate({}, {}, credits), {'Alice': {'2027-01-01': 20}})

    def test_failure_on_second_page_does_not_lose_or_duplicate_credit(self):
        page = 200, json.dumps([pull(n, merged=None) for n in range(1, 100)] + [pull(100)])
        old = [dict(source='desk', kind='audit', ref='A5', user='alice', points=20)]
        ci.save('lean_credits.json', old)
        self.get.side_effect = [page, (503, ''), page, (200, json.dumps([pull(100), pull(101)]))]
        with self.assertRaises(RuntimeError):
            pr_credits.sync()
        self.assertEqual(ci.load('lean_credits.json', []), old)
        pr_credits.sync()
        self.assertIn('&page=2', self.get.call_args.args[0])
        b, = ci.board([])
        self.assertEqual((b['points'], b['lean_points'], b['pr_points']), (40, 20, 20))
        self.assertEqual(activity.aggregate({}, {}, ci.load('lean_credits.json', []))['alice']['2027-01-01'], 20)

    def test_lean_resync_preserves_pr_credit_and_honors(self):
        ci.save('lean_credits.json', [dict(source='AI4math', kind='audit', user='Alice', points=9)])
        self.get.return_value = 200, json.dumps([pull(21)])
        pr_credits.sync()
        for _ in range(2):
            lean_desk.sync(dict(forms={}, claims={}))
        b, = ci.load('leaderboard.json', [])
        self.assertEqual((b['points'], b['early_points'], b['pr_points']), (10, 9, 10))

    def test_fork_does_not_update_parent_ledger(self):
        with mock.patch.dict(os.environ, GITHUB_REPOSITORY='other/desk'):
            pr_credits.sync()
        self.get.assert_not_called()
