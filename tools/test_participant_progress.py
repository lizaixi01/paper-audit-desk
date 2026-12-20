"""个人进度、推荐预览和并发提交。不访问真实 GitHub。"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import desk
import participant as agent


class Progress(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(mock.patch.dict(os.environ, PAPER_DESK_HOME=str(self.root)))
        self.enterContext(mock.patch.object(agent, 'current_user', return_value='Ann'))
        self.enterContext(mock.patch.object(desk, 'JSON', False))
        self.index = dict(ref='local', lean={}, duties={}, leases={}, tasks=[], credits=[])
        self.data = {'papers.json': [], 'progress.json': {'users': {}}, 'proposals.json': [], 'submissions.json': []}
        self.enterContext(mock.patch.object(agent, 'snapshot', return_value=self.index))
        self.enterContext(mock.patch.object(agent, 'progress_file', side_effect=lambda ref, name: self.data[name]))
        self.send = self.enterContext(mock.patch.object(desk, 'gh', return_value='https://github.com/example/repo/issues/33'))
        self.enterContext(mock.patch.object(desk, 'tidy', side_effect=AssertionError('不应改动 GitHub')))
        self.pid = '2501.01234'

    def test_mine_prioritizes_assigned_duties_and_includes_claims_and_progress(self):
        self.index['leases'][self.pid] = dict(status='claimed', user='ann')
        self.index['duties']['A9.claim_1'] = dict(user='Ann', paper='2401.12345', at=desk.now())
        self.index['lean']['claims'] = {'A9.claim_1': dict(id='A9.claim_1', user='Bob', status='pending', label='Lemma 3')}
        self.index['credits'] = [dict(user='Bob', kind='audit', paper=self.pid, total=117, finished=36, complete=False)] * 2
        self.data['progress.json']['users']['ann'] = dict(papers=[dict(paper=self.pid, act=True, done=2, wait=1, rows=[{}])])
        self.data['proposals.json'] = [dict(id=self.pid, user='Bob', status='pending')]
        page = agent.dispatch('my_progress', limit=1)
        self.assertEqual(page['totals'], dict(todo=2, waiting=0, papers=1, recommended=0))
        self.assertEqual(page['overview'], dict(assigned_reviews=1, todo_papers=1, waiting_papers=0, ended_papers=0, recommended=0))
        self.assertEqual(page['todo'][0]['status'], 'duty')
        self.assertIn('desk.py second', page['next'])
        self.assertNotIn('rows', page['papers'][0])
        self.assertEqual(page['papers'][0]['audit'], dict(finished=36, total=117, complete=False))
        second = agent.dispatch('my_progress', limit=1, offset=page['next_offset'])
        self.assertEqual(second['todo'][0]['status'], 'claimed')
        self.assertIsNone(second['next_offset'])
        self.assertEqual(agent.dispatch('my_progress', paper=self.pid + 'v3')['totals']['todo'], 1)
        self.assertEqual(list(self.root.iterdir()), [])
        self.send.assert_not_called()

    def test_only_my_recommendations_latest_and_legacy_credit(self):
        self.data['proposals.json'] = [
            dict(id=self.pid, user='ANN', issue=1, status='rejected'),
            dict(id=self.pid, user='Ann', issue=3, status='waiting_pdf'),
            dict(id='2301.01234', user='someone', issue=4, status='accepted')]
        self.index['credits'] = [dict(kind='recommend', paper='2401.01234', user='ann', points=24)]
        rows = agent.dispatch('my_progress')
        self.assertEqual(rows['totals']['recommended'], 2)
        self.assertEqual(rows['recommended'][0]['next'], 'python3 desk.py status 3 --json')
        self.assertEqual(rows['recommended'][1]['points'], 24)
        self.assertEqual((rows['todo'], rows['next']), ([], ''))
        self.assertEqual(agent.dispatch('my_progress', offset=-1)['status'], 'error')
        self.assertEqual(agent.dispatch('my_progress', limit=500)['status'], 'error')
        self.assertEqual(agent.dispatch('my_progress', user='Bob')['next'], 'my_progress')
        self.send.assert_not_called()

    def test_read_only_cli_does_not_close_issues(self):
        with (mock.patch.object(desk, 'get', side_effect=lambda name: [] if name == 'lean_credits.json' else {}),
              mock.patch.object(desk, 'soft_get', side_effect=lambda name, default: default),
              mock.patch.object(desk, 'has_scope', return_value=True),
              mock.patch.object(desk, 'latest_ai_auth_errors', return_value=[]),
              mock.patch.object(desk, 'out') as out,
              mock.patch.object(desk, 'self_update'),
              mock.patch('sys.argv', ['desk.py', 'mine', '--read-only', '--user', 'Ann', '--json'])):
            desk.main()
        self.assertEqual(out.call_args.args[0]['user'], 'Ann')
        self.send.assert_not_called()

    def test_default_is_preview_and_never_claims(self):
        result = agent.dispatch('recommend_paper', paper='https://arxiv.org/pdf/' + self.pid + 'v2')
        self.assertEqual((result['status'], result['paper'], result['preview']), ('ready', self.pid, True))
        for args in (dict(paper='--help'), dict(paper=self.pid, note='a' * 501), dict(paper=self.pid, preview=0)):
            self.assertEqual(agent.dispatch('recommend_paper', **args)['status'], 'error')
        self.assertEqual(list(self.root.iterdir()), [])
        self.send.assert_not_called()

    def test_known_rows_never_post(self):
        pid = 'doi:10.1111/example'
        for state in ('waiting_metadata', 'waiting_pdf', 'pending', 'accepted'):
            self.data['proposals.json'] = [dict(id=pid, user='Bob', status=state, issue=9)]
            blocked = agent.dispatch('recommend_paper', paper=pid, preview=False)
            self.assertEqual((blocked['reason'], blocked['screen'], blocked['issue']), ('duplicate', state, 9))
            if state.startswith('waiting'):
                self.assertIsNone(desk.add_blocker(pid, self.data.get, supplement=True))
        self.data['proposals.json'] = [dict(id=pid, user='Ann', status='rejected', note='旧理由')]
        self.assertEqual(agent.dispatch('recommend_paper', paper=pid, note='旧理由', preview=False)['status'], 'blocked')
        self.assertEqual(agent.dispatch('recommend_paper', paper=pid, note='新理由')['status'], 'ready')
        self.index['tasks'] = [dict(id=self.pid)]
        self.assertEqual(agent.dispatch('recommend_paper', paper=self.pid, preview=False)['reason'], 'duplicate')
        self.send.assert_not_called()

    def test_50_retries_share_a_single_receipt(self):
        def retry(i):
            return agent.dispatch('recommend_paper', paper=self.pid + 'v2', note='定理 8', preview=False)
        with ThreadPoolExecutor(max_workers=50) as pool:
            replies = list(pool.map(retry, range(50)))
        self.assertEqual({r['status'] for r in replies}, {'pending'})
        self.assertEqual(retry(0)['url'], self.send.return_value)
        self.send.assert_called_once_with('--title', 'add ' + self.pid, body='定理 8')
        self.assertFalse((self.root / 'plans.sqlite').exists())

    def test_unknown_receipt_does_not_post_twice(self):
        self.send.side_effect = SystemExit('gh 失败')
        first = agent.dispatch('recommend_paper', paper=self.pid, preview=False)
        second = agent.dispatch('recommend_paper', paper=self.pid, preview=False)
        self.assertEqual((first['next'], second['status'], second['url']), ('my_progress', 'pending', ''))
        self.assertEqual(self.send.call_count, 1)
