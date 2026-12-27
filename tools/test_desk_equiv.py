"""本机等价证明只能作为候选，不改变正式验收条件。"""
import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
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
