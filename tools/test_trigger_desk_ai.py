import sys
import unittest
import urllib.error
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import trigger_desk_ai  # noqa: E402


class TriggerDeskAiTest(unittest.TestCase):
    def test_skips_when_idle_without_calling_api(self):
        calls = []

        def api(method, path, payload=None):
            calls.append((method, path, payload))
            return {}

        res = trigger_desk_ai.maybe_dispatch(
            'fast', token='tok', api=api,
            planner=lambda lane: {'lane': lane, 'total': 0, 'shards': 0},
        )
        self.assertEqual(res['action'], 'skip')
        self.assertEqual(res['reason'], 'idle')
        self.assertEqual(calls, [])

    def test_dispatches_when_no_other_pending_even_if_self_in_progress(self):
        calls = []

        def api(method, path, payload=None):
            calls.append((method, path, payload))
            if method == 'GET':
                return {'workflow_runs': [
                    {'id': 100, 'status': 'in_progress'},
                    {'id': 99, 'status': 'completed'},
                ]}
            return {}

        res = trigger_desk_ai.maybe_dispatch(
            'slow', repo='o/r', token='tok', ref='main', current_run_id='100',
            api=api, planner=lambda lane: {'lane': lane, 'total': 12, 'shards': 2},
        )
        self.assertEqual(res['action'], 'dispatched')
        self.assertEqual(len(calls), 2)
        self.assertEqual(calls[1][0], 'POST')
        self.assertIn('/actions/workflows/desk-ai-slow.yml/dispatches', calls[1][1])
        self.assertEqual(calls[1][2], {'ref': 'main'})

    def test_skips_when_another_run_is_already_pending(self):
        calls = []

        def api(method, path, payload=None):
            calls.append((method, path, payload))
            return {'workflow_runs': [
                {'id': 101, 'status': 'pending'},
                {'id': 100, 'status': 'in_progress'},
            ]}

        res = trigger_desk_ai.maybe_dispatch(
            'fast', repo='o/r', token='tok', current_run_id='100',
            api=api, planner=lambda lane: {'lane': lane, 'total': 5, 'shards': 2},
        )
        self.assertEqual(res['action'], 'skip')
        self.assertEqual(res['reason'], 'already_pending')
        self.assertEqual(res['pending_id'], 101)
        self.assertEqual(len(calls), 1)

    def test_ignores_current_run_id_and_handles_http_errors_gracefully(self):
        def api(method, path, payload=None):
            if method == 'GET':
                return {'workflow_runs': [{'id': 200, 'status': 'queued'}]}
            raise urllib.error.HTTPError(path, 403, 'Forbidden', {}, None)

        res = trigger_desk_ai.maybe_dispatch(
            'fast', repo='o/r', token='tok', current_run_id='200',
            api=api, planner=lambda lane: {'lane': lane, 'total': 3, 'shards': 1},
        )
        self.assertEqual(res['action'], 'error')
        self.assertEqual(res['reason'], 'http_403')


class EmptyQueueTest(unittest.TestCase):
    def setUp(self):
        self.row = dict(id=202, status='queued', event='workflow_dispatch', head_branch='main',
                        run_attempt=1, path='.github/workflows/desk-ai-slow.yml', head_sha='abc',
                        actor={'login': 'github-actions[bot]'}, triggering_actor={'login': 'github-actions[bot]'},
                        created_at='2000-01-01T00:00:00Z', updated_at='2000-01-01T00:00:00Z')

    def probe(self, rows, jobs=None, again=None, ref='main'):
        self.calls = []

        def api(method, path, payload=None):
            self.calls.append((method, path, payload))
            if method == 'POST':
                return {}
            if '/jobs?' in path:
                if isinstance(jobs, Exception):
                    raise jobs
                return {'total_count': 0, 'jobs': []} if jobs is None else jobs
            return {'workflow_runs': rows if len(self.calls) == 1 or again is None else again}

        return trigger_desk_ai.maybe_dispatch(
            'slow', repo='o/r', ref=ref, current_run_id='99', api=api, planner=lambda _: {'total': 3, 'shards': 1})

    def test_only_idle_bot_can_be_replaced_and_only_after_rechecking(self):
        result = self.probe([self.row, {'id': 201, 'status': 'completed'}])
        self.assertEqual(result['action'], 'dispatched')
        self.assertEqual(result['reason'], 'empty_queue_timeout')
        self.assertEqual(result['empty_run_id'], 202)
        self.assertEqual([a[0] for a in self.calls], ['GET', 'GET', 'GET', 'POST'])
        self.assertEqual(self.calls[1][1], '/repos/o/r/actions/runs/202/jobs?filter=all&per_page=1')
        self.assertEqual(self.calls[0], self.calls[2])
        self.assertEqual(self.calls[3], ('POST', '/repos/o/r/actions/workflows/desk-ai-slow.yml/dispatches',
                                        {'ref': 'main'}))

    def test_never_replace_other_queues_or_manual_requests(self):
        now = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        for patch in [dict(status='pending'), dict(status='waiting'), dict(status='requested'),
                      dict(created_at=now, updated_at=now), dict(updated_at=now), dict(created_at=None),
                      dict(created_at='bad', updated_at='bad'), dict(event='schedule'), dict(run_attempt=2),
                      dict(head_branch='topic'), dict(path='wrong'), dict(actor={'login': 'user'}),
                      dict(triggering_actor={'login': 'user'}), dict(actor=None), dict(id=None)]:
            with self.subTest(patch=patch):
                self.assertEqual(self.probe([{**self.row, **patch}])['reason'], 'already_pending')
                self.assertEqual(len(self.calls), 1)
        self.assertEqual(self.probe([self.row], ref='topic')['action'], 'skip')
        for status in ['in_progress', 'queued', 'pending', 'waiting', 'requested']:
            self.assertEqual(self.probe([self.row, {'id': 203, 'status': status}])['action'], 'skip')
            self.assertEqual(len(self.calls), 1)

    def test_never_retry_a_run_with_jobs_or_without_evidence(self):
        for jobs in [{'total_count': 1, 'jobs': [{'status': 'queued'}]}, {}, {'total_count': 0},
                     {'total_count': 0, 'jobs': [{'status': 'completed'}]}]:
            with self.subTest(jobs=jobs):
                self.assertEqual(self.probe([self.row], jobs)['action'], 'skip')
                self.assertEqual(len(self.calls), 2)
        self.assertEqual(self.probe([self.row], TimeoutError())['action'], 'error')
        self.assertEqual(len(self.calls), 2)

    def test_queue_changed_while_checking_jobs(self):
        for again in [[], [dict(self.row, status='in_progress')], [dict(self.row, run_attempt=2)],
                      [dict(self.row, id=203)], [dict(self.row, updated_at='changed')],
                      [self.row, {'id': 203, 'status': 'pending'}]]:
            with self.subTest(again=again):
                self.assertEqual(self.probe([self.row], again=again)['action'], 'skip')
                self.assertEqual([a[0] for a in self.calls], ['GET', 'GET', 'GET'])


if __name__ == '__main__':
    unittest.main()
