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
        self.row = dict(id=202, run_number=2761, status='queued', event='workflow_dispatch', head_branch='main',
                        run_attempt=1, path='.github/workflows/desk-ai-slow.yml', head_sha='abc',
                        actor={'login': 'github-actions[bot]'}, triggering_actor={'login': 'github-actions[bot]'},
                        created_at='2000-01-01T00:00:00Z', updated_at='2000-01-01T00:00:00Z')
        self.older = dict(self.row, id=198, run_number=2759, head_sha='old')
        self.done = dict(self.row, id=200, run_number=2760, status='completed', conclusion='success')

    def probe(self, rows, jobs=None, again=None, ref='main'):
        self.calls = []

        def api(method, path, payload=None):
            self.calls.append((method, path, payload))
            if method == 'POST':
                return {}
            if '/jobs?' in path:
                result = jobs(path) if callable(jobs) else jobs
                if isinstance(result, Exception):
                    raise result
                return {'total_count': 0, 'jobs': []} if result is None else result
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

    def test_repeated_empty_dispatches_only_wake_once(self):
        older = self.older
        current = {'id': 99, 'status': 'in_progress'}
        done = self.done
        result = self.probe([self.row, current, done, older], again=[older, self.row, current, done])
        self.assertEqual(result['action'], 'dispatched')
        self.assertEqual(result['empty_run_id'], 202)
        self.assertEqual(result['empty_run_ids'], [202, 198])
        self.assertEqual([a[0] for a in self.calls], ['GET', 'GET', 'GET', 'GET', 'POST'])
        self.assertEqual(self.calls[0], self.calls[3])
        self.assertIn('/runs/202/jobs?', self.calls[1][1])
        self.assertIn('/runs/198/jobs?', self.calls[2][1])
        self.assertEqual(self.calls[4][2], {'ref': 'main'})

    def test_several_stale_runs_still_make_only_one_request(self):
        rows = [self.row, self.older, dict(self.row, id=197, run_number=2758),
                dict(self.row, id=196, run_number=2757), self.done]
        result = self.probe(rows)
        self.assertEqual(result['empty_run_ids'], [202, 198, 197, 196])
        self.assertEqual([a[0] for a in self.calls], ['GET'] * 6 + ['POST'])
        self.assertEqual(self.probe(rows, again=rows[1:])['action'], 'skip')
        self.assertEqual(self.probe(rows, again=rows + [dict(self.row, id=201)])['action'], 'skip')

    def test_do_not_pile_up_if_the_last_wake_may_also_be_waiting(self):
        pair = [self.row, self.older]
        for rows in [pair, [self.row, dict(self.older, run_number=None), self.done],
                     [self.row, dict(self.older, run_number=2761), self.done],
                     pair + [dict(self.done, run_number=2758)], pair + [dict(self.done, run_number=2762)],
                     pair + [dict(self.done, event='schedule')], pair + [dict(self.done, conclusion='failure')],
                     pair + [dict(self.done, actor={'login': 'human'})]]:
            with self.subTest(rows=rows):
                self.assertEqual(self.probe(rows)['action'], 'skip')
                self.assertEqual(len(self.calls), 1)
        self.assertEqual(self.probe(pair + [self.done], again=pair)['action'], 'skip')
        self.assertEqual([a[0] for a in self.calls], ['GET'] * 4)

    def test_no_job_queries_if_any_sibling_is_not_an_empty_candidate(self):
        fresh = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        for change in [dict(status='in_progress'), dict(id=202), dict(head_sha=None),
                       dict(created_at=fresh, updated_at=fresh), dict(status='pending'),
                       dict(actor={'login': 'human'}), dict(triggering_actor={'login': 'human'}),
                       dict(actor='bot'), dict(run_attempt=True), dict(run_attempt=2),
                       dict(head_branch='topic'), dict(event='schedule')]:
            with self.subTest(change=change):
                sibling = {**self.older, **change}
                self.assertEqual(self.probe([self.row, sibling, self.done])['reason'], 'already_pending')
                self.assertEqual(len(self.calls), 1)

    def test_second_has_job_or_unreliable_count(self):
        sibling = self.older
        for response in [{'total_count': 1, 'jobs': [{}]}, {'total_count': False, 'jobs': []},
                         {'total_count': 0, 'jobs': [{}]}, {}, TimeoutError()]:
            with self.subTest(response=response):
                def for_run(path):
                    return response if '/runs/198/' in path else {'total_count': 0, 'jobs': []}

                result = self.probe([self.row, sibling, self.done], jobs=for_run)
                self.assertIn(result['action'], ('skip', 'error'))
                self.assertEqual([a[0] for a in self.calls], ['GET', 'GET', 'GET'])

    def test_entire_snapshot_is_rechecked(self):
        older = self.older
        for changed in [dict(status='completed'), dict(status='in_progress'), dict(id=197),
                        dict(head_sha='different'), dict(run_attempt=2), dict(event='schedule'),
                        dict(actor={'login': 'human'}), dict(triggering_actor=None),
                        dict(head_branch='topic'), dict(path='wrong'), dict(updated_at='changed')]:
            with self.subTest(changed=changed):
                after = [self.row, {**older, **changed}, self.done]
                self.assertEqual(self.probe([self.row, older, self.done], again=after)['action'], 'skip')
                self.assertEqual([a[0] for a in self.calls], ['GET'] * 4)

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
