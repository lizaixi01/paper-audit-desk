"""质量回执、保底名额和实际派发。全部用离线样本。"""
import json
import os
from pathlib import Path
import threading
import time
import unittest
from unittest.mock import patch

import ai_desk as desk
import pirten
import pirten_quality as quality


def snapshot(**overrides):
    return json.dumps(dict(dict(run=42, checked=int(time.time()), passed=40, judged=42,
                                pending=0, cap=32, previous=1, clean=True, window=0), **overrides))


class QualityBudget(unittest.TestCase):
    def limit(self, **values):
        return quality.plan(snapshot(**values), '42')['limit']

    def test_entire_batch_may_fail(self):
        self.assertEqual(self.limit(passed=19, judged=21), 0)
        self.assertEqual(self.limit(passed=26, judged=28), 0)
        self.assertEqual(self.limit(passed=27, judged=29), 1)
        self.assertEqual(self.limit(passed=35, judged=37), 1)
        self.assertEqual(self.limit(passed=36, judged=38), 2)
        self.assertEqual(self.limit(passed=305, judged=307, previous=16), 16)
        self.assertEqual(self.limit(passed=306, judged=308, previous=16), 32)
        for judged in range(1, 301):
            for passed in range(max(0, judged-36), judged+1):
                n = self.limit(passed=passed, judged=judged, previous=0)
                if n:
                    self.assertGreaterEqual(passed * 10, (judged+n) * 9)

    def test_rolling_window_may_lose_successes(self):
        self.assertEqual(self.limit(passed=46, judged=50, previous=4, window=50), 1)
        self.assertEqual(self.limit(passed=45, judged=50, previous=4, window=50), 0)
        self.assertEqual(self.limit(passed=50, judged=50, previous=4, window=50), 4)
        self.assertEqual(self.limit(passed=46, judged=49, previous=4, window=50), 2)
        self.assertEqual(self.limit(passed=50, judged=51, previous=4, window=50), 0)
        for j in range(1, 51):
            for p in range(j+1):
                n = self.limit(passed=p, judged=j, previous=4, window=50)
                # 最早的记录全合格。实际逐条追加未通过，核对每一个中间值。
                history = [True] * p + [False] * (j-p)
                for _ in range(n):
                    history = (history + [False])[-50:]
                    self.assertGreaterEqual(sum(history)*10, len(history)*9)

    def test_trial_requires_both_fresh_receipt_and_matching_single_authorization(self):
        auth = 'observe-coding:42:' + 'a' * 40 + ':equiv:math/0506081:v3'
        good = dict(passed=19, judged=21, trial=auth)
        raw = snapshot(**good)
        self.assertEqual(quality.plan(raw, '42')['limit'], 0)
        self.assertEqual(quality.plan(snapshot(passed=19, judged=21), '42', trial=auth)['limit'], 0)
        self.assertEqual(quality.plan(raw, '42', trial=auth)['limit'], 1)
        self.assertEqual(quality.plan(snapshot(passed=45, judged=50, window=50, trial=auth),
                                      '42', trial=auth)['limit'], 1)
        self.assertEqual(quality.plan('{"trial":"x",' + raw[1:], '42', trial=auth)['limit'], 0)
        for invalid in [dict(passed=18), dict(checked=int(time.time()) - 901), dict(trial=True),
                        dict(trial=auth[:-1] + '2'), dict(cap=0), dict(previous=0), dict(previous=2),
                        dict(clean=False), dict(pending=1), dict(window=25), dict(passed=27, judged=29)]:
            with self.subTest(invalid=invalid):
                self.assertEqual(quality.plan(snapshot(**{**good, **invalid}), '42', trial=auth)['limit'], 0)
        for invalid in [auth + ',equiv:2401.00001:v1', auth.replace('42:', '43:'),
                        auth.replace('equiv:', 'hunt:'), auth.replace('a'*40, 'a'*7), auth+' ', '', True]:
            with self.subTest(invalid=invalid):
                self.assertEqual(quality.plan(snapshot(passed=19, judged=21, trial=invalid),
                                              '42', trial=invalid)['limit'], 0)

    def test_never_jump_or_exceed_current_cap(self):
        for previous, want in [(0, 1), (1, 2), (2, 4), (4, 8), (8, 16), (16, 32), (32, 32)]:
            self.assertEqual(self.limit(passed=9500, judged=10000, previous=previous), want)
        self.assertEqual(self.limit(passed=9499, judged=10000, previous=16), 16)
        self.assertEqual(self.limit(passed=951, judged=1000, previous=8, cap=6), 4)
        self.assertEqual(self.limit(passed=951, judged=1000, previous=8, cap=1), 1)

    def test_absent_stale_pending_failed_or_malformed_blocks(self):
        for bad in ('', 'null', '[]', '{}', '0', None, 'not-json', 'x'*2048, '{"cap":0,'+snapshot()[1:]):
            self.assertEqual(quality.plan(bad, '42')['limit'], 0)
        for v in [dict(checked=int(time.time())-901), dict(checked=int(time.time())+5),
                  dict(run=41), dict(previous=3), dict(pending=1), dict(clean=False),
                  dict(clean=1), dict(passed=True), dict(judged=0), dict(passed=43),
                  dict(cap=0), dict(cap='8'), dict(window=5), dict(unknown='x')]:
            with self.subTest(v=v):
                self.assertEqual(self.limit(**v), 0)


class ProtectedDispatch(unittest.TestCase):
    def setUp(self):
        self.sha = 'f'*40
        self.scope = 'equiv:2401.00001:v2,equiv:2401.00002:v1'
        env = dict(PIRTEN_PROJECT=self.scope, PIRTEN_SLOTS='2', PIRTEN_SHARD='0',
                   PIRTEN_LEAN_TOOLS='1', PIRTEN_OBSERVE_ONLY='1', PIRTEN_CHECKOUT=self.sha,
                   PIRTEN_ENABLED=f'observe-coding:42:{self.sha}:{self.scope}',
                   PIRTEN_QUALITY=snapshot(), PIRTEN_API_KEY='fixture',
                   GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_REF='refs/heads/main',
                   GITHUB_RUN_NUMBER='42', GITHUB_RUN_ATTEMPT='1', GITHUB_SHA=self.sha,
                   GITHUB_ACTOR='owner', GITHUB_REPOSITORY_OWNER='owner')
        m = patch.dict(os.environ, env, clear=True)
        m.start()
        self.addCleanup(m.stop)

    def test_bound_per_run_even_for_one_project(self):
        self.assertEqual(pirten.dispatch_mode(), 'observe')
        for v in [dict(PIRTEN_SLOTS='1'), dict(PIRTEN_SLOTS='3'), dict(PIRTEN_OBSERVE_ONLY='0'),
                  dict(PIRTEN_QUALITY=''), dict(PIRTEN_QUALITY=snapshot(cap=1)),
                  dict(PIRTEN_QUALITY=snapshot(passed=19, judged=21)), dict(GITHUB_ACTOR='other'),
                  dict(PIRTEN_CHECKOUT='a'*40), dict(GITHUB_RUN_ATTEMPT='2'), dict(PIRTEN_ENABLED='project')]:
            with self.subTest(v=v), patch.dict(os.environ, v):
                self.assertEqual(pirten.dispatch_mode(), '')
        for x in [self.scope+' ', self.scope+',', self.scope.replace('00002', '00001'),
                  self.scope.replace('equiv:', 'hunt:'), self.scope.split(',')[0]]:
            with self.subTest(scope=x), patch.dict(os.environ, PIRTEN_PROJECT=x, PIRTEN_QUALITY=snapshot(passed=19, judged=21),
                                                   PIRTEN_ENABLED=f'observe-coding:42:{self.sha}:{x}'):
                self.assertEqual(pirten.dispatch_mode(), '')

    def test_pending_zero_and_receipt_rechecked_before_session(self):
        with pirten.coding_batch():
            batch = pirten._batch.get()
            project = batch.project(('equiv', '2401.00001', 'v2', pirten.MODEL))
            with patch.dict(os.environ, PIRTEN_QUALITY=snapshot(pending=1)):
                with self.assertRaises(pirten.Deferred), batch.running(project, None):
                    self.fail('不能启动')
            self.assertEqual(batch.starts, 0)
            self.assertEqual(batch.new_sessions, 0)

    def test_trial_never_opens_a_second_session_or_falls_back(self):
        scope = self.scope.split(',')[0]
        auth = f'observe-coding:42:{self.sha}:{scope}'
        receipt = snapshot(passed=19, judged=21, trial=auth)
        with patch.dict(os.environ, PIRTEN_TRIAL='1', PIRTEN_PROJECT=scope, PIRTEN_SLOTS='1',
                        PIRTEN_ENABLED=auth, PIRTEN_QUALITY=receipt), pirten.coding_batch():
            self.assertEqual(pirten.dispatch_mode(), 'observe')
            for change in [dict(PIRTEN_TRIAL='0'), dict(PIRTEN_TRIAL='yes'), dict(PIRTEN_SLOTS='2'),
                           dict(PIRTEN_OBSERVE_ONLY='0', PIRTEN_ENABLED='project'),
                           dict(PIRTEN_QUALITY=snapshot()), dict(PIRTEN_ENABLED=auth[:-1]+'3'),
                           dict(GITHUB_ACTOR='other'), dict(GITHUB_RUN_ATTEMPT='2'), dict(GITHUB_RUN_NUMBER='43'),
                           dict(PIRTEN_CHECKOUT='b'*40), dict(PIRTEN_PROJECT=self.scope),
                           dict(PIRTEN_SHARD='1'), dict(PIRTEN_LEAN_TOOLS='0'), dict(GITHUB_EVENT_NAME='schedule')]:
                with self.subTest(change=change), patch.dict(os.environ, change):
                    self.assertEqual(pirten.dispatch_mode(), '')
            batch = pirten._batch.get()
            project = batch.project(('equiv', '2401.00001', 'v2', pirten.MODEL))
            with batch.running(project, None):
                pass
            with self.assertRaises(pirten.Deferred), batch.running(project, None):
                self.fail('会话丢失后不能补开')
            self.assertEqual(batch.new_sessions, 1)

    def test_every_stage_has_a_hard_session_limit_and_allows_original_threads(self):
        for size in quality.STAGES:
            papers = [f'2401.{i:05d}' for i in range(size)]
            scope = ','.join('equiv:' + paper + ':v1' for paper in papers)
            step = threading.Barrier(size, timeout=10)
            env = dict(PIRTEN_PROJECT=scope, PIRTEN_SLOTS=str(size),
                       PIRTEN_ENABLED=f'observe-coding:42:{self.sha}:{scope}',
                       PIRTEN_QUALITY=snapshot(passed=400, judged=402, previous=size//2))
            with self.subTest(size=size), patch.dict(os.environ, env), pirten.coding_batch():
                batch = pirten._batch.get()
                self.assertEqual(pirten.dispatch_mode(), 'observe')

                def run(paper):
                    project = batch.project(('equiv', paper, 'v1', pirten.MODEL))
                    with batch.admit(project), batch.running(project, None):
                        project.thread_id = paper
                    with batch.admit(project), batch.running(project, None):
                        step.wait()
                    return paper

                self.assertEqual(desk._run_jobs(papers, run, 1, lambda: False, project_for=str), papers)
                self.assertEqual((batch.peak, batch.new_sessions, batch.starts), (size, size, 2*size))
                extra = batch.project(('equiv', '2401.99999', 'v1', pirten.MODEL))
                with self.assertRaises(pirten.Deferred), batch.running(extra, None):
                    self.fail('不能补位')

    def test_expired_before_start_keeps_active_session_but_prevents_new_ones(self):
        with pirten.coding_batch():
            batch = pirten._batch.get()
            a, b = [batch.project((*key, pirten.MODEL)) for key in pirten.requested_projects()]
            with batch.running(a, None):
                a.thread_id = 'started'
            with patch.dict(os.environ, PIRTEN_QUALITY=snapshot(checked=int(time.time())-901)):
                with self.assertRaises(pirten.Deferred), batch.running(b, None):
                    self.fail('过期不能新开')
                with batch.running(a, None):
                    self.assertEqual(batch.new_sessions, 1)
            with self.assertRaises(pirten.Deferred), batch.running(b, None):
                self.fail('本批不能重新放行')

    def test_cap_does_not_admit_arbitrary_lists(self):
        for scope in [self.scope + ' ', self.scope + ',', self.scope.replace('00002', '00001'),
                      self.scope.replace('equiv:', 'hunt:'), self.scope + ',equiv:2401.00003:v2']:
            with self.subTest(scope=scope), patch.dict(
                    os.environ, PIRTEN_PROJECT=scope, PIRTEN_SLOTS='32',
                    PIRTEN_QUALITY=snapshot(passed=400, judged=402, previous=16),
                    PIRTEN_ENABLED=f'observe-coding:42:{self.sha}:{scope}'):
                self.assertEqual(pirten.dispatch_mode(), '')

    def test_preflight_and_sweep_use_same_receipt(self):
        raw = (Path(__file__).resolve().parents[1]/'.github/workflows/desk-ai-slow.yml').read_text()
        self.assertEqual(raw.count('PIRTEN_QUALITY:'), 2)
        self.assertEqual(raw.count("PIRTEN_TRIAL: ${{ inputs.pirten_trial && '1' || '0' }}"), 2)
        self.assertIn("!inputs.pirten_observe && !inputs.pirten_trial", raw)
        self.assertIn("PIRTEN_RESUME_ON_DISCONNECT: ${{ !inputs.pirten_trial &&", raw)
        self.assertIn('vars.PIRTEN_QUALITY', raw)
        self.assertIn('vars.PIRTEN_SLOTS', raw.split('id: pirten_gate', 1)[1].split('id: pirten_binding', 1)[0])
        self.assertNotIn('secrets.PIRTEN_API_KEY', raw)
