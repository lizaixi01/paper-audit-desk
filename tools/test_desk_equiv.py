"""本机等价证明只能作为候选，不改变正式验收条件。"""
import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import Mock, patch

import ai_desk as desk
import desk_equiv as drafts
import lean_check
import lean_desk as ld


class EquivDrafts(unittest.TestCase):
    source = 'import Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := Iff.rfl\n'

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for p in (patch.object(lean_check, 'module_path', lambda name: self.root / name),
                  patch.object(ld, 'load_duties', return_value={}),
                  patch.object(desk, 'llm_equiv', return_value=True),
                  patch.object(desk, '_past_deadline', return_value=False)):
            p.start()
            self.addCleanup(p.stop)
        self.cid, self.sid = 'A10.claim_1', 'A10s1'
        self.c = dict(id=self.cid, form='A10', paper='1234.00001', status='refuted', label='T1',
                      user='first', result=dict(kind='refute', issue=99), equiv=[], reports=[], reviews=[])
        other = self.sid + '.claim_1'
        self.s = dict(forms={'A10': dict(id='A10', paper=self.c['paper'], issue=10, version='v1', user='first'),
                             self.sid: dict(id=self.sid, paper=self.c['paper'], issue=11, version='v1',
                                            user=ld.AI_USER, second_of=self.cid)},
                      claims={self.cid: self.c, other: dict(self.c, id=other, form=self.sid, equiv=[], user=ld.AI_USER)})
        for fid in self.s['forms']:
            lean_check.module_path('Audit.' + fid).write_text('def claim_1 : Prop := ∀ n : Nat, n = n')
        self.row = drafts.encode(self.s, self.c, self.source)
        env = patch.dict(os.environ, {drafts.VARIABLE: json.dumps([self.row])})
        env.start()
        self.addCleanup(env.stop)

    @contextlib.contextmanager
    def public_solver(self):
        client = Mock(public_inline=True, concurrency=2)
        client.try_tactic.return_value = dict(status='stuck', committed=False, cache_hit=True, neg_cache_hit=True)
        failure = dict(ok=False, attempts=0, errors=['模型出错：没有可用的模型渠道'])
        stamp = '2026-01-01T00:00:00Z'
        with (patch.dict(os.environ, {drafts.VARIABLE: '[]'}),
              patch.dict(desk.CALLS, {}, clear=True), ld.review_at(stamp),
              patch.object(desk.ci, 'now', return_value=stamp),
              patch.object(desk.maxlean_mcp, 'available', return_value=True),
              patch.object(desk.maxlean_mcp, 'default_client', return_value=client),
              patch.object(desk, '_try_auto_equiv', return_value=None),
              patch.object(desk, '_build_solution_workspace', return_value=('theorem t : True := by sorry', ())),
              patch.object(desk, 'equiv_chain', return_value=[]),
              patch.object(desk, 'retry_chain', return_value=failure) as fallback):
            yield client, fallback

    @contextlib.contextmanager
    def local_solver(self):
        stamp = '2026-01-01T00:00:00Z'
        failure = dict(ok=False, attempts=0, errors=['模型出错：没有可用的模型渠道'])
        miss = dict(ok=False, fault=False, errors=['unsolved goals\n⊢ P ↔ Q'])
        with (patch.dict(os.environ, {drafts.VARIABLE: '[]'}),
              patch.dict(desk.CALLS, {}, clear=True), ld.review_at(stamp),
              patch.object(desk.ci, 'now', return_value=stamp),
              patch.object(lean_check, '_lsp_enabled', return_value=True),
              patch.object(lean_check, 'check_solution', return_value=miss) as check,
              patch.object(desk.maxlean_mcp, 'available', return_value=False),
              patch.object(desk, 'equiv_chain', return_value=[]),
              patch.object(desk, 'retry_chain', return_value=failure) as fallback):
            yield check, fallback

    def test_local_probe_statistics_go_to_artifact_without_changing_model_usage(self):
        def run(s, cid, *args):
            desk._record_lsp_probe(0, dict(ok=False, fault=False, errors=['private diagnostic']))
            return dict(kind='second', claim=cid, error='timeout')

        with (patch.dict(desk.LSP_PROBES, clear=True), patch.dict(os.environ, {drafts.VARIABLE: '[]'}),
              patch.object(ld, 'state', return_value=self.s), patch.object(ld, 'apply_ai'),
              patch.object(desk, 'todo', return_value=([], [self.c], [], [], [], [])),
              patch.object(desk, 'main_todo', return_value=[]), patch.object(desk, 'usage', return_value=None),
              patch.object(desk, 'second', side_effect=run), patch.object(desk.ci, 'load', return_value=[])):
            result = desk.sweep(self.root, lane='slow', fetch=Mock(), check_sol=Mock(), workers=1, limits=dict(second=1))
            saved = json.loads((self.root / 'ai.json').read_text())
            self.assertEqual(result['lsp_probes'], saved['lsp_probes'])
            self.assertEqual(saved['lsp_probes']['uncached']['count'], 1)
            self.assertNotIn('private diagnostic', json.dumps(saved))
            self.assertNotIn('uncached', saved['calls'])
            self.assertEqual(saved['tokens'], {})
            desk.LSP_PROBES['uncached']['count'] = 999
            self.assertEqual(result['lsp_probes']['uncached']['count'], 1)

    def test_probe_timing_counts_real_checks_not_cached_or_injected_results(self):
        with self.local_solver() as (check, _), patch.dict(desk.LSP_PROBES, clear=True):
            row = desk.second(self.s, self.cid)
            ld.apply_ai(self.s, row)
            self.assertEqual(desk.LSP_PROBES['miss']['count'], 1)
            desk.second(self.s, self.cid)
            self.assertEqual(check.call_count, 1)
            self.assertEqual(desk.CALLS['lsp_stuck_skip'], 1)
            desk._try_auto_equiv(self.s, self.cid, self.sid, '', Mock(return_value=dict(ok=True)))
            self.assertEqual(sum(v['count'] for v in desk.LSP_PROBES.values()), 1)
            self.assertNotIn('miss', desk.CALLS)

    def test_probe_diagnostics_distinguish_timeouts_without_caching_them(self):
        outcomes = [
            ('timeout', dict(ok=False, fault=True, errors=['LSP 检查超时'])),
            ('unavailable', dict(ok=False, fault=False, errors=['跳过非 LSP 探测'])),
            ('fault', dict(ok=False, fault=True, errors=['private infrastructure text'])),
            ('uncached', dict(ok=False, fault=False, errors=['personal input'])),
            ('exception', OSError('private path')),
            ('solved', dict(ok=True, fault=False, errors=[])),
        ]
        with self.local_solver() as (check, _), patch.dict(desk.LSP_PROBES, clear=True):
            check.side_effect = [obj for _, obj in outcomes]
            misses = {}
            for status, _ in outcomes:
                r = desk._try_auto_equiv(self.s, self.cid, self.sid, '', check, misses)
                self.assertEqual(bool(r and r['ok']), status == 'solved')
                self.assertEqual(desk.LSP_PROBES[status]['count'], 1)
                self.assertFalse(misses)
            self.assertNotIn('private', json.dumps(desk.LSP_PROBES))
            self.assertNotIn('personal', json.dumps(desk.LSP_PROBES))
            self.assertEqual(check.call_count, len(outcomes))

    def test_three_nested_batches_share_actual_lean_capacity(self):
        lock = threading.Lock()
        barrier = threading.Barrier(3, timeout=4)
        peak = active = 0

        def probe(*args, **kwargs):
            nonlocal peak, active
            self.assertEqual(kwargs, dict(lsp_only=True, lsp_timeout=8))
            with lock:
                active += 1
                peak = max(peak, active)
            try:
                barrier.wait()
                return dict(ok=False, fault=False, errors=['unsolved goals'])
            finally:
                with lock:
                    active -= 1

        def run(_):
            return desk._try_auto_equiv(self.s, self.cid, self.sid, '', check, {})

        with (self.local_solver() as (check, fallback), patch.dict(desk.LSP_PROBES, clear=True),
              patch.object(desk, '_LSP_PROBE_SLOTS', None),
              patch.object(lean_check, '_lsp_pool', return_value=Mock(workers=[1, 2, 3])) as pool):
            check.side_effect = probe
            rows = desk._map_deadline(range(3), lambda _: desk._map_deadline(range(3), run, 3), 3)
            self.assertEqual(rows, [[None] * 3] * 3)
            self.assertEqual((peak, active, check.call_count), (3, 0, 9))
            self.assertEqual(desk.LSP_PROBES['miss']['count'], 9)
            pool.assert_called_once()
            fallback.assert_not_called()

    def test_probe_wait_is_bounded_and_never_caches_a_deferred_request(self):
        misses = {}
        slots = Mock()
        with (self.local_solver() as (check, _), patch.dict(desk.LSP_PROBES, clear=True),
              patch.object(desk, '_LSP_PROBE_SLOTS', slots),
              patch.object(desk._TLS, 'deadline', 120, create=True),
              patch.object(desk.time, 'time', return_value=100) as clock):
            def run():
                return desk._try_auto_equiv(self.s, self.cid, self.sid, '', check, misses)

            slots.acquire.return_value = False
            self.assertIsNone(run())
            slots.acquire.assert_called_once_with(timeout=12)
            slots.release.assert_not_called()
            clock.return_value = 114
            self.assertIsNone(run())
            self.assertEqual(slots.acquire.call_count, 1)
            clock.return_value = 80

            def late(**kw):
                self.assertEqual(kw, dict(timeout=16))
                clock.return_value = 121
                return True

            slots.acquire.side_effect = late
            self.assertIsNone(run())
            slots.release.assert_called_once()
            check.assert_not_called()
            self.assertFalse(misses)
            self.assertEqual(desk.LSP_PROBES['deferred']['count'], 3)

    def test_probe_error_returns_slot_and_cached_miss_never_queues(self):
        slots = threading.BoundedSemaphore(1)
        with (self.local_solver() as (check, _), patch.object(desk, '_LSP_PROBE_SLOTS', slots)):
            check.side_effect = OSError('broken worker')
            row = desk._try_auto_equiv(self.s, self.cid, self.sid, '', check, {})
            self.assertFalse(row['ok'])
            self.assertTrue(slots.acquire(blocking=False))
            slots.release()
            check.side_effect = None
            ld.apply_ai(self.s, desk.second(self.s, self.cid))
            with patch.object(desk, '_lsp_probe_slots') as get:
                desk.second(self.s, self.cid)
                get.assert_not_called()

    def test_probe_measurements_are_reset_and_milliseconds_are_aggregated(self):
        with patch.dict(desk.LSP_PROBES, clear=True):
            with patch.object(desk.time, 'monotonic', return_value=3.0):
                desk._record_lsp_probe(2.500, None)
                desk._record_lsp_probe(2.750, None)
            self.assertEqual(desk.LSP_PROBES, {'exception': dict(count=2, total_ms=750, max_ms=500)})
            desk.reset_providers()
            self.assertFalse(desk.LSP_PROBES)

    def test_local_probe_defers_only_the_same_tactic_and_not_other_routes(self):
        with self.local_solver() as (check, fallback):
            row = desk.second(self.s, self.cid)
            ld.apply_ai(self.s, row)
            info = self.c['ai_equiv']
            self.assertEqual(info['lsp_stuck'], row['lsp_stuck'])
            self.assertNotIn('mcp_stuck', info)
            self.assertEqual(info['tries'], 0)
            with (ld.review_at('2026-01-01T03:59:59Z'),
                  patch.object(desk.maxlean_mcp, 'available', return_value=True),
                  patch.object(desk.maxlean_mcp, 'default_client', return_value=Mock(public_inline=True)),
                  patch.object(desk, '_mcp_try_solve_equiv_oneshot', return_value=None) as mcp):
                again = desk.second(self.s, self.cid)
                mcp.assert_called_once()
                self.assertNotIn('lsp_stuck', again)
                ld.apply_ai(self.s, again)
            self.assertEqual((check.call_count, fallback.call_count), (1, 2))
            self.assertEqual(desk.CALLS['lsp_stuck_skip'], 1)
            self.assertEqual(info['lsp_stuck']['at'], '2026-01-01T00:00:00Z')
            with ld.review_at('2026-01-01T04:00:00Z'):
                self.assertIn('lsp_stuck', desk.second(self.s, self.cid))
            self.assertEqual(check.call_count, 2)
            self.assertEqual(info['tries'], 0)

    def test_local_probe_never_caches_faults_or_unknown_errors(self):
        with self.local_solver() as (check, _):
            for result in [None, {}, dict(ok=False, fault=True, errors=['unsolved goals'])] + [
                    dict(ok=False, fault=False, errors=errors) for errors in (
                        [], ['跳过非 LSP 探测'], ['没有结果'], ['Tactic failed: timeout'],
                        ['unsolved goals', 'maximum recursion depth reached'],
                        ['Tactic \'simp\' failed: maximum number of heartbeats exceeded'])]:
                check.return_value = result
                self.assertNotIn('lsp_stuck', desk.second(self.s, self.cid))
            self.assertEqual(check.call_count, 9)

    def test_only_the_explicit_lean_probe_budget_counts_as_deterministic(self):
        budget = '(deterministic) timeout at `whnf`, maximum number of heartbeats (30000) has been reached'
        missing = f"(kernel) unknown constant 'Sub.S{self.sid[1:]}.solution'"
        def cached(errors):
            return desk._lsp_tactic_miss(dict(ok=False, fault=False, errors=errors), self.sid)
        for errors in [[budget], [missing, budget], [budget, missing],
                       ['Tactic `simp` failed with a nested error:\n' + budget +
                        '\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit.' +
                        '\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.']]:
            self.assertTrue(cached(errors))
        for errors in [None, 9, 'unsolved goals', [missing], [budget, 'LSP timeout'], [budget, None],
                       [budget + '\ninterrupted'], [budget.replace('30000', '200000')],
                       [budget, missing.replace('solution', 'other')]]:
            self.assertFalse(cached(errors))

    def test_local_probe_retries_changed_input_and_keeps_new_drafts_first(self):
        with self.local_solver() as (check, _):
            row = desk.second(self.s, self.cid)
            ld.apply_ai(self.s, row)
            for change in [patch.object(lean_check, 'LSP_HEADER', 'other'),
                           patch.object(lean_check, 'LEAN', self.root),
                           patch.object(desk, '_auto_equiv_source', return_value=self.source)]:
                with change:
                    desk.second(self.s, self.cid)
            self.assertEqual(check.call_count, 4)
            with patch.dict(os.environ, {drafts.VARIABLE: json.dumps([self.row])}):
                check.return_value = dict(ok=True)
                fresh = desk.second(self.s, self.cid)
                self.assertEqual(fresh['equiv']['draft_key'], self.row['key'])
                self.assertEqual(desk.CALLS['equiv_draft_ok'], 1)
                self.assertNotIn('lsp_stuck', fresh)
            self.assertEqual(check.call_count, 5)
            ld.apply_ai(self.s, fresh)
            self.assertNotIn('lsp_stuck', self.c['ai_equiv'])

    def test_local_probe_not_used_for_participant_only_or_new_second(self):
        with self.local_solver() as (check, _):
            ld.apply_ai(self.s, desk.second(self.s, self.cid))
            with patch.object(desk, 'llm_equiv', return_value=False):
                self.assertNotIn('lsp_stuck', desk.second(self.s, self.cid))
            misses = {}
            desk._try_auto_equiv(self.s, self.cid, self.sid, 'fresh', check, misses)
            self.assertFalse(misses)
            self.assertEqual(check.call_count, 3)

    def test_local_batch_miss_is_per_pair_and_cannot_survive_changed_sources(self):
        with self.local_solver() as (check, _):
            other, sid = 'A10.claim_2', 'A10s2'
            self.s['claims'][other] = dict(self.c, id=other, equiv=[])
            self.s['forms'][sid] = dict(self.s['forms'][self.sid], id=sid, second_of=other)
            b = lean_check.module_path('Audit.' + sid)
            b.write_text('def claim_1 : Prop := True')
            rows = desk.equiv_batch(self.s, [self.cid, other])
            self.assertNotEqual(rows[0]['lsp_stuck']['key'], rows[1]['lsp_stuck']['key'])
            ld.apply_ai(self.s, rows[0])
            b.write_text('def claim_1 : Prop := False')
            ld.apply_ai(self.s, rows[1])
            self.assertNotIn('ai_equiv', self.s['claims'][other])
            fresh = desk.equiv_batch(self.s, [self.cid, other])
            self.assertEqual([r['claim'] for r in fresh if 'lsp_stuck' in r], [other])
            self.assertEqual(check.call_count, 3)

    @contextlib.contextmanager
    def outage(self):
        with (patch.dict(os.environ, {'BACKUP_API_KEY': 'test', 'BACKUP_MODEL': 'same',
                                      'BACKUP_FALLBACK_MODEL': 'same'}, clear=True),
              patch.object(desk, 'DEAD', {'strong', 'backup', 'peer'}),
              patch.dict(desk.CALLS, {}, clear=True),
              patch.object(desk, 'call', side_effect=AssertionError('不应发请求')) as call):
            yield
            call.assert_not_called()

    def test_pause_requires_all_configured_writers_including_alternates(self):
        with self.outage():
            self.assertTrue(desk._writers_paused())
            for name in ('PIRTEN_API_KEY', 'FREE_API_KEY', 'STEP_API_KEY', 'BACKUP_FALLBACK_MODEL'):
                with self.subTest(name=name), patch.dict(os.environ, {name: 'another'}):
                    self.assertFalse(desk._writers_paused())
            desk.DEAD.remove('strong')
            with patch.dict(desk.COOLDOWN, {'strong': float('inf')}):
                self.assertFalse(desk._writers_paused())

    def test_paused_writer_still_checks_staged_proof_and_maxlean(self):
        with self.outage(), self.public_solver() as (client, fallback):
            check = Mock(return_value=dict(ok=True))
            with patch.dict(os.environ, {drafts.VARIABLE: json.dumps([self.row])}):
                ready = desk.second(self.s, self.cid, check_sol=check)
            self.assertEqual(ready['equiv']['draft_key'], self.row['key'])
            check.assert_called_once()
            client.try_tactic.assert_not_called()
            row = desk.second(self.s, self.cid)
            client.try_tactic.assert_called_once()
            fallback.assert_not_called()
            self.assertTrue(ld.transient_errors(row['equiv']['errors']))
            self.assertEqual(desk.CALLS['equiv_deferred'], 1)
            ld.apply_ai(self.s, row)
            self.assertEqual(self.c['ai_equiv']['tries'], 0)
            self.assertEqual(self.c['ai_equiv']['mcp_stuck'], row['mcp_stuck'])

    def test_outage_keeps_solved_batch_items_without_rebuilding_prompts(self):
        other, sid = 'A10.claim_2', 'A10s2'
        self.s['claims'][other] = dict(self.c, id=other, equiv=[])
        self.s['forms'][sid] = dict(self.s['forms'][self.sid], id=sid, second_of=other)
        solved = dict(ok=True, source=self.source, attempts=0, errors=[])
        pending = [(other, sid, '')]
        with (self.outage(), patch.object(desk, '_precheck_equivs', return_value=({self.cid: solved}, pending)),
              patch.object(desk, '_lean_statements') as prompt, patch.object(desk, '_run_equiv') as single):
            rows = desk.equiv_batch(self.s, [self.cid, other])
            self.assertEqual([r['claim'] for r in rows], [self.cid, other])
            self.assertEqual(rows[0]['equiv'], solved)
            self.assertTrue(ld.transient_errors(rows[1]['equiv']['errors']))
            self.assertEqual(desk.CALLS['equiv_deferred'], 1)
            prompt.assert_not_called()
            single.assert_not_called()

    def test_paused_blind_write_preserves_reuse_and_skips_unneeded_download(self):
        self.s['forms'].pop(self.sid)
        ids = [self.cid, 'A10.claim_2', 'A10.claim_3']
        for cid in ids[1:]:
            self.s['claims'][cid] = dict(self.c, id=cid, equiv=[])
        source = 'def claim_1 : Prop := True'
        with (self.outage(), patch.object(desk, 'paper_source') as fetch,
              patch.object(desk, '_reusable_equiv', return_value=None),
              patch.object(desk, '_reusable_second', side_effect=[None, (source, 'Lemma 2'), None, None]),
              patch.object(desk, '_try_auto_equiv', return_value=dict(ok=True))):
            rows = desk.second_batch(self.s, ids, check_batch=Mock(return_value=dict(ok=True)))
            self.assertEqual([r['claim'] for r in rows], ids)
            self.assertEqual(rows[1]['source'], source)
            self.assertTrue(rows[1]['equiv']['ok'])
            for r in (rows[0], rows[2], desk.second(self.s, self.cid)):
                self.assertTrue(ld.transient_errors(r['errors']))
                ld.apply_ai(self.s, r)
                self.assertEqual(self.s['claims'][r['claim']]['ai_second']['tries'], 0)
            self.assertEqual(desk.CALLS['second_deferred'], 3)
            fetch.assert_not_called()

    def test_outage_rechecks_reusable_items_if_the_batch_compile_failed(self):
        self.s['forms'].pop(self.sid)
        other = 'A10.claim_2'
        self.s['claims'][other] = dict(self.c, id=other, equiv=[])
        source = 'def claim_1 : Prop := True'
        check = Mock(return_value=dict(ok=True))
        with (self.outage(), patch.object(desk, 'paper_source') as fetch,
              patch.object(desk, '_reusable_equiv', return_value=None),
              patch.object(desk, '_reusable_second', side_effect=[(source, 'Lemma 1'), None, (source, 'Lemma 1')]),
              patch.object(desk, '_try_auto_equiv', return_value=dict(ok=True))):
            rows = desk.second_batch(self.s, [self.cid, other], check=check,
                                     check_batch=Mock(return_value=dict(ok=False)))
            self.assertEqual(rows[0]['source'], source)
            self.assertTrue(rows[0]['equiv']['ok'])
            self.assertTrue(ld.transient_errors(rows[1]['errors']))
            check.assert_called_once()
            fetch.assert_not_called()

    def test_outage_does_not_block_injected_ask(self):
        with self.outage():
            ask = Mock(return_value='```lean\n' + self.source + '```')
            r = desk.second(self.s, self.cid, ask=ask, check_sol=Mock(return_value=dict(ok=True)))
            ask.assert_called_once()
            self.assertTrue(r['equiv']['ok'])

    def test_cached_miss_skips_only_unchanged_probe_and_never_slides(self):
        with self.public_solver() as (client, fallback):
            row = desk.second(self.s, self.cid)
            self.assertFalse(row['equiv']['ok'])
            ld.apply_ai(self.s, row)
            info = self.c['ai_equiv']
            self.assertEqual(info['tries'], 0)
            self.assertEqual(info['mcp_stuck'], row['mcp_stuck'])
            self.assertTrue(ld.equiv_retryable(self.s, self.c))
            with ld.review_at('2026-01-01T03:59:59Z'):
                repeated = desk.second(self.s, self.cid)
                self.assertNotIn('mcp_stuck', repeated)
                ld.apply_ai(self.s, repeated)
            self.assertEqual(info['mcp_stuck']['at'], '2026-01-01T00:00:00Z')
            self.assertEqual((client.try_tactic.call_count, fallback.call_count), (1, 2))
            self.assertEqual((desk.CALLS['mcp_stuck_hit'], desk.CALLS['mcp_stuck_skip']), (1, 1))
            with ld.review_at('2026-01-01T04:00:00Z'):
                desk.second(self.s, self.cid)
            with patch.object(desk, '_build_solution_workspace', return_value=('new stub by sorry', ())):
                desk.second(self.s, self.cid)
            with patch.dict(self.s['forms'][self.sid], version='v2'):
                desk.second(self.s, self.cid)
            self.assertEqual(client.try_tactic.call_count, 4)
            with patch.dict(os.environ, {drafts.VARIABLE: json.dumps([self.row])}):
                solved = desk.second(self.s, self.cid, check_sol=Mock(return_value=dict(ok=True)))
            self.assertTrue(solved['equiv']['ok'])
            ld.apply_ai(self.s, solved)
            self.assertNotIn('mcp_stuck', info)
            self.assertTrue(self.c['equiv'])

    def test_only_explicit_clean_negative_cache_hit_can_defer_probe(self):
        with self.public_solver() as (client, _):
            tr = client.try_tactic.return_value
            for change in [dict(status='timeout'), dict(neg_cache_hit=False), dict(cache_hit=False),
                           dict(is_error=True), dict(fault=True), dict(errors=['network']), dict(code='partial')]:
                with self.subTest(change), patch.dict(tr, change):
                    self.assertNotIn('mcp_stuck', desk.second(self.s, self.cid))
            client.try_tactic.side_effect = TimeoutError()
            self.assertNotIn('mcp_stuck', desk.second(self.s, self.cid))
            client.try_tactic.side_effect = None
            for ctx in (patch.object(client, 'public_inline', False), patch.object(desk, 'llm_equiv', return_value=False)):
                with ctx:
                    misses = {}
                    desk._mcp_try_solve_equiv_oneshot(self.s, self.cid, self.sid, '', None, misses)
                    self.assertFalse(misses)
            del self.s['forms'][self.sid]
            misses = {}
            desk._mcp_try_solve_equiv_oneshot(self.s, self.cid, self.sid, 'new', None, misses)
            self.assertFalse(misses)

    def test_batch_probe_keeps_misses_separate_and_ignores_stale_inputs(self):
        with self.public_solver() as (client, _):
            cid2, sid2 = 'A10.claim_2', 'A10s2'
            self.s['claims'][cid2] = dict(self.c, id=cid2, equiv=[])
            self.s['forms'][sid2] = dict(self.s['forms'][self.sid], id=sid2, second_of=cid2)
            lean_check.module_path('Audit.' + sid2).write_text('def claim_1 : Prop := True')
            rows = desk.equiv_batch(self.s, [self.cid, cid2])
            self.assertNotEqual(rows[0]['mcp_stuck']['key'], rows[1]['mcp_stuck']['key'])
            ld.apply_ai(self.s, rows[0])
            self.s['forms'][sid2]['version'] = 'v2'
            ld.apply_ai(self.s, rows[1])
            self.assertNotIn('ai_equiv', self.s['claims'][cid2])
            again = desk.equiv_batch(self.s, [self.cid, cid2])
            self.assertEqual([r['claim'] for r in again if 'mcp_stuck' in r], [cid2])
            self.assertEqual(client.try_tactic.call_count, 3)

    def test_bad_or_future_miss_does_not_block(self):
        with self.public_solver() as (client, _):
            row = desk.second(self.s, self.cid)
            for bad in [None, 'bad', {}, dict(key=3), dict(row['mcp_stuck'], at='2026-01-01T00:00:01Z'),
                        dict(row['mcp_stuck'], at='?'), dict(row['mcp_stuck'], key='bad')]:
                self.assertFalse(ld.recent_equiv_miss(bad))
                ld.apply_ai(self.s, dict(row, mcp_stuck=bad))
                self.assertNotIn('mcp_stuck', self.c['ai_equiv'])
            self.assertEqual(client.try_tactic.call_count, 1)

    def old_pair(self):
        self.s['forms']['A10']['at'] = '2026-12-14T00:00:00Z'
        self.s['claims'][self.sid + '.claim_1']['status'] = 'second'
        self.c.update(ai_equiv=dict(tries=3, errors=['unsolved goals']), differ=dict(outcome='unclear'))
        self.row = drafts.encode(self.s, self.c, self.source)
        os.environ['DESK_AI_LIMITS'] = 'legacy=0,legacy_claims=' + self.cid
        os.environ[drafts.VARIABLE] = json.dumps([self.row])

    def test_exhausted_pair_needs_explicit_release_and_a_new_bound_proof(self):
        self.old_pair()
        self.assertFalse(ld.equiv_retryable(self.s, self.c))
        self.assertEqual(desk.plan(s=self.s)['counts']['second'], 1)
        for env in [{'DESK_AI_LIMITS': 'legacy=0'}, {'DESK_AI_LIMITS': 'legacy=1'},
                    {drafts.VARIABLE: ''}, {drafts.VARIABLE: json.dumps([self.row] * 2)},
                    {drafts.VARIABLE: json.dumps([dict(self.row, key='stale')])}]:
            with patch.dict(os.environ, env):
                self.assertFalse(desk.todo(self.s)[1])
        with patch.dict(os.environ, {drafts.VARIABLE: ''}), patch.object(ld, 'state', return_value=self.s), \
                contextlib.redirect_stdout(io.StringIO()) as stdout:
            self.assertEqual(drafts.main(['list']), 0)
            self.assertIn(self.cid, json.loads(stdout.getvalue())['claims'])

    def test_supplement_uses_only_the_sandbox_and_preserves_history(self):
        self.old_pair()
        check = Mock(return_value=dict(ok=True))
        with patch.object(ld, 'state', return_value=self.s), patch.object(desk, 'usage', return_value=None), \
                patch.object(desk, 'second', side_effect=AssertionError('unexpected model retry')), \
                patch.object(desk, 'equiv_batch', side_effect=AssertionError('unexpected batch')):
            result = desk.sweep(None, lane='slow', workers=1, check_sol=check, ask=Mock(),
                                limits=dict(cover=0, main=0, hunt=0, differ=0, equiv_audit=0))
        check.assert_called_once_with('10s1', 'Audit.A10.claim_1 ↔ Audit.A10s1.claim_1',
                                      self.source, ['Audit.A10', 'Audit.A10s1'])
        row, = result['results']
        self.assertTrue(row['supplement'])
        self.assertTrue(row['equiv']['ok'])
        for _ in range(2):
            ld.apply_ai(self.s, row, write=True)
        self.assertEqual(self.c['ai_equiv'], dict(tries=3, errors=['unsolved goals']))
        self.assertEqual(self.c['differ'], dict(outcome='unclear'))
        self.assertTrue(ld.blind_equivalent(self.s, self.c))
        self.assertEqual(len(self.c['equiv']), 1)
        self.assertNotIn('nv', self.c['equiv'][0])
        self.assertFalse(desk.todo(self.s)[1])

    def test_only_reject_a_definitive_failure_of_this_exact_proof(self):
        self.old_pair()
        timeout = desk._supplement_equiv(self.s, self.cid, Mock(side_effect=TimeoutError), ld.legacy_claims())
        self.assertFalse(ld.apply_ai(self.s, timeout))
        self.assertEqual(desk.todo(self.s)[1], [self.c])
        for r in (dict(ok=False, fault=True), dict(ok=False, errors=['unsolved goals', 'LSP timeout']),
                  dict(ok=True, errors=['error']), dict(ok='true'), None, {}):
            v = desk._supplement_equiv(self.s, self.cid, Mock(return_value=r), ld.legacy_claims())
            self.assertFalse(ld.apply_ai(self.s, v))
            self.assertEqual(desk.todo(self.s)[1], [self.c])
        check = Mock(return_value=dict(ok=False, errors=['unsolved goals']))
        v = desk._supplement_equiv(self.s, self.cid, check, ld.legacy_claims())
        self.assertFalse(ld.apply_ai(self.s, v))
        self.assertEqual(self.c['ai_equiv']['tries'], 3)
        self.assertFalse(desk.todo(self.s)[1])
        self.assertFalse(self.c['equiv'])
        new = drafts.encode(self.s, self.c, self.source.replace('Iff.rfl', 'by rfl'))
        with patch.dict(os.environ, {drafts.VARIABLE: json.dumps([new])}):
            self.assertEqual(desk.todo(self.s)[1], [self.c])

    def test_supplement_stops_on_new_verdict_lease_or_changed_inputs(self):
        self.old_pair()
        v = desk._supplement_equiv(self.s, self.cid, Mock(return_value=dict(ok=True)), ld.legacy_claims())
        self.assertFalse(ld.stale_peer_reply(self.s, v))
        self.assertTrue(ld.stale_peer_reply(self.s, {k: x for k, x in v.items() if k != 'supplement'}))
        self.assertTrue(ld.stale_peer_reply(self.s, dict(v, supplement='yes')))
        for p in [patch.dict(self.c, differ=dict(outcome='original')), patch.dict(self.c, differ={}),
                  patch.dict(self.c, reports=[dict(status='open')]), patch.dict(self.c, appeal=dict(status='open')),
                  patch.dict(os.environ, {drafts.VARIABLE: ''}), patch.dict(os.environ, {'DESK_AI_LIMITS': 'legacy=0'}),
                  patch.object(ld, 'load_duties', return_value={self.cid: {}}),
                  patch.object(ld, '_superseded_claims_cached', return_value={self.cid}),
                  patch.dict(self.s['claims'][self.sid + '.claim_1'], status='retired'),
                  patch.dict(self.s['claims'][self.sid + '.claim_1'], user='first')]:
            with p:
                self.assertTrue(ld.stale_peer_reply(self.s, v))
                self.assertFalse(ld.apply_ai(self.s, v))
                self.assertFalse(self.c['equiv'])
        for eq in [None, dict(v['equiv'], draft_key='old'), dict(v['equiv'], source='fake'),
                   dict(v['equiv'], ok='yes'), dict(v['equiv'], fault=True)]:
            self.assertTrue(ld.stale_peer_reply(self.s, dict(v, equiv=eq)))
        lean_check.module_path('Audit.A10s1').write_text('def claim_1 : Prop := False')
        self.assertFalse(desk.todo(self.s)[1])
        self.assertFalse(ld.apply_ai(self.s, v))
        self.assertEqual(self.c['ai_equiv'], dict(tries=3, errors=['unsolved goals']))

    def test_recheck_exact_goal_then_use_existing_recording(self):
        check = Mock(return_value=dict(ok=True))
        with patch.object(desk, '_run_equiv', side_effect=AssertionError('unexpected fallback')):
            v = desk.second(self.s, self.cid, check_sol=check)
        check.assert_called_once_with('10s1', 'Audit.A10.claim_1 ↔ Audit.A10s1.claim_1',
                                      self.source, ['Audit.A10', 'Audit.A10s1'])
        self.assertEqual(v['equiv']['draft_key'], self.row['key'])
        self.assertFalse(ld.stale_peer_reply(self.s, v))
        self.assertFalse(self.c['equiv'])
        ld.apply_ai(self.s, v)
        self.assertEqual(self.c['equiv'][0]['user'], ld.AI_USER)
        self.assertEqual(self.c['equiv'][0]['other'], 'A10s1.claim_1')
        ld.apply_ai(self.s, v)
        self.assertEqual(len(self.c['equiv']), 1)

    def test_bad_proof_falls_back_and_sandbox_fault_preserves_budget(self):
        with patch.object(desk, '_run_equiv', return_value=dict(ok=False)) as fallback:
            v = desk.second(self.s, self.cid, check_sol=Mock(return_value=dict(ok=False)))
            self.assertFalse(v['equiv']['ok'])
            v = desk.second(self.s, self.cid, check_sol=Mock(return_value=dict(ok=False, fault=True)))
            self.assertEqual(fallback.call_count, 1)
        ld.apply_ai(self.s, v)
        self.assertEqual(self.c['ai_equiv']['tries'], 0)
        self.assertFalse(self.c['equiv'])

    def test_missing_changed_or_ambiguous_inputs(self):
        for raw in ('oops', '{}', '[{}]', json.dumps([self.row] * 2),
                    json.dumps([dict(self.row, source=self.source + '-- changed')]),
                    json.dumps([dict(self.row, ok=True)])):
            with self.subTest(raw=raw), patch.dict(os.environ, {drafts.VARIABLE: raw}):
                self.assertIsNone(drafts.lookup(self.s, self.c))
        for patcher in (patch.object(ld, 'load_duties', return_value={self.cid: {}}),
                        patch.object(desk, 'llm_equiv', return_value=False),
                        patch.dict(self.s['forms'][self.sid], version='v2'),
                        patch.dict(self.s['forms'][self.sid], second_of='other')):
            with patcher:
                self.assertIsNone(drafts.lookup(self.s, self.c))
        lean_check.module_path('Audit.A10').unlink()
        self.assertIsNone(drafts.lookup(self.s, self.c))

    def test_late_results_do_not_count_or_consume_attempts(self):
        v = desk.second(self.s, self.cid, check_sol=Mock(return_value=dict(ok=True)))
        for patcher in (patch.dict(self.c['result'], issue=98),
                        patch.object(ld, 'load_duties', return_value={self.cid: {}}),
                        patch.dict(v['equiv'], source='sorry'), patch.dict(v, input_key=None)):
            with patcher:
                self.assertTrue(ld.stale_peer_reply(self.s, v))
                ld.apply_ai(self.s, v)
        lean_check.module_path('Audit.A10s1').write_text('def claim_1 : Prop := False')
        self.assertIsNone(drafts.lookup(self.s, self.c))
        ld.apply_ai(self.s, v)
        self.assertNotIn('ai_equiv', self.c)
        self.assertFalse(self.c['equiv'])

    def test_reject_bad_source(self):
        for src in ('', 'import Audit.A11\n' + self.source, 'def fake : Nat := 0',
                    self.source.replace('Iff.rfl', 'by sorry'), self.source + ' ' * 40000):
            with self.assertRaises(ValueError):
                drafts.encode(self.s, self.c, src)

    def test_cli_never_overwrites_or_claims_compilation(self):
        src, out = self.root / 'proof.lean', self.root / 'row.json'
        src.write_text(self.source)
        args = [self.cid, '--source', str(src), '--out', str(out)]
        stdout = io.StringIO()
        with patch.object(ld, 'state', return_value=self.s), patch.object(desk, 'todo', return_value=([], [self.c])), \
                contextlib.redirect_stdout(stdout):
            self.assertEqual(drafts.main(['list']), 0)
            self.assertEqual(drafts.main(['prepare', *args]), 0)
            self.assertEqual(drafts.main(['prepare', *args]), 1)
            self.assertEqual(drafts.main(['check', *args]), 0)
            self.c['result']['issue'] += 1
            self.assertEqual(drafts.main(['check', *args]), 1)
        self.assertEqual(json.loads(out.read_text()), self.row)
        self.assertIs(json.loads(stdout.getvalue().splitlines()[1])['compiled'], False)

    def test_staged_second_and_equiv_jobs_run_before_llm_jobs_without_duplication(self):
        import desk_draft

        def add_pair(cid, sid, paper, *, handed_off=False, with_second=True):
            fid = cid.split('.')[0]
            self.s['forms'][fid] = dict(
                id=fid, paper=paper, issue=int(fid[1:]), version='v1', user='first',
                at='2026-12-14T00:00:00Z' if handed_off else '2026-12-20T00:00:00Z',
            )
            c = dict(id=cid, form=fid, paper=paper, status='refuted', label='T1',
                     user='first', result=dict(kind='refute', issue=int(fid[1:])),
                     equiv=[], reports=[], reviews=[])
            if handed_off:
                c.update(ai_equiv=dict(tries=3, errors=['unsolved goals']), differ=dict(outcome='unclear'))
            self.s['claims'][cid] = c
            lean_check.module_path('Audit.' + fid).write_text('def claim_1 : Prop := ∀ n : Nat, n = n')
            if with_second:
                self.s['forms'][sid] = dict(
                    id=sid, paper=paper, issue=int(fid[1:]) + 1, version='v1',
                    user=ld.AI_USER, second_of=cid,
                )
                other = sid + '.claim_1'
                self.s['claims'][other] = dict(
                    id=other, form=sid, paper=paper, status='second', label='T1',
                    user=ld.AI_USER, equiv=[], reports=[], reviews=[],
                )
                lean_check.module_path('Audit.' + sid).write_text('def claim_1 : Prop := ∀ n : Nat, n = n')
            return c

        c_daily_llm = add_pair('A20.claim_1', 'A20s1', '1234.00020', handed_off=False, with_second=True)
        c_daily_staged = add_pair('A21.claim_1', 'A21s1', '1234.00021', handed_off=False, with_second=True)
        c_rel_llm = add_pair('A22.claim_1', 'A22s1', '1234.00022', handed_off=True, with_second=True)
        c_rel_staged = add_pair('A23.claim_1', 'A23s1', '1234.00023', handed_off=True, with_second=True)
        c_rel_supp = add_pair('A24.claim_1', 'A24s1', '1234.00024', handed_off=True, with_second=True)
        c_daily_draft = add_pair('A25.claim_1', 'A25s1', '1234.00025', handed_off=False, with_second=False)

        eq_rows = [
            drafts.encode(self.s, c_daily_staged,
                          'import Audit.A21\nimport Audit.A21s1\ntheorem solution : Audit.A21.claim_1 ↔ Audit.A21s1.claim_1 := Iff.rfl\n'),
            drafts.encode(self.s, c_rel_staged,
                          'import Audit.A23\nimport Audit.A23s1\ntheorem solution : Audit.A23.claim_1 ↔ Audit.A23s1.claim_1 := Iff.rfl\n'),
            drafts.encode(self.s, c_rel_supp,
                          'import Audit.A24\nimport Audit.A24s1\ntheorem solution : Audit.A24.claim_1 ↔ Audit.A24s1.claim_1 := Iff.rfl\n'),
        ]
        # Give c_rel_llm a retryable handed-off state (no exhausted differ)
        c_rel_llm.pop('differ', None)
        c_rel_llm['ai_equiv'] = dict(tries=0)
        c_rel_staged.pop('differ', None)
        c_rel_staged['ai_equiv'] = dict(tries=0)

        sec_rows = [dict(claim=c_daily_draft['id'], kind='second', text='draft')]
        order = []

        def fake_second(s, cid, *args):
            order.append(('second', cid))
            return dict(kind='second', claim=cid, ok=True)

        def fake_supp(s, cid, *args):
            order.append(('supp', cid))
            return dict(kind='second', claim=cid, supplement=True, ok=True, existing=True, equiv=dict(ok=True))

        queued = [c_daily_llm, c_daily_draft, c_daily_staged, c_rel_llm, c_rel_supp, c_rel_staged]
        env = {
            drafts.VARIABLE: json.dumps(eq_rows),
            desk_draft.VARIABLE: '[]',
            'DESK_AI_LIMITS': 'legacy=0,second=10,legacy_claims=A22.claim_1+A23.claim_1+A24.claim_1',
        }
        with (patch.dict(os.environ, env),
              patch.object(ld, 'state', return_value=self.s),
              patch.object(ld, 'apply_ai'),
              patch.object(desk, 'usage', return_value=None),
              patch.object(desk, '_writers_paused', return_value=True),
              patch.object(desk, 'todo', return_value=([], queued, [], [], [], [])),
              patch.object(desk, 'main_todo', return_value=[]),
              patch.object(desk.ci, 'load', return_value=[]),
              patch.object(desk_draft, 'rows', side_effect=lambda var=desk_draft.VARIABLE:
                           {r['claim']: r for r in eq_rows} if var == drafts.VARIABLE else {r['claim']: r for r in sec_rows}),
              patch.object(desk, 'second', side_effect=fake_second),
              patch.object(desk, '_supplement_equiv', side_effect=fake_supp)):
            desk.sweep(None, lane='slow', workers=1, check_sol=Mock(return_value=dict(ok=True)),
                       limits=dict(cover=0, main=0, hunt=0, differ=0, equiv_audit=0, second=10, proved=0, legacy=0,
                                   legacy_claims='A22.claim_1+A23.claim_1+A24.claim_1'))

        self.assertEqual(order, [
            ('second', 'A25.claim_1'),   # daily staged draft first
            ('second', 'A21.claim_1'),   # daily staged equiv first
            ('supp', 'A24.claim_1'),     # released supplement second (once)
            ('second', 'A23.claim_1'),   # released staged equiv second (once)
            ('second', 'A20.claim_1'),   # non-staged daily LLM job third
            ('second', 'A22.claim_1'),   # non-staged released LLM job last
        ])
        self.assertEqual(len(order), len(set(order)))

