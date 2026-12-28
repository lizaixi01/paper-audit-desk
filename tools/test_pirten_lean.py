import json
import os
from pathlib import Path
import re
import subprocess
import time
import unittest
from unittest.mock import Mock, patch
import urllib.error
import urllib.request

import ai_desk as desk
import maxlean_mcp
import pirten
import pirten_lean as bridge


CODE = 'import Mathlib\ndef claim_1 : Prop := 1 + 1 = 2'
PAIR = 'Audit.A12.claim_7 ↔ Audit.A12s7.claim_1 : Prop'


class SessionTools(unittest.TestCase):
    def setUp(self):
        self.client = Mock()
        self.client.search.return_value = dict(batch=[dict(query='Real.sqrt', found=True, name='Real.sqrt',
                                                          trace='private information')])
        self.client.check.return_value = dict(status='ok', error_count=0, sorry_count=0, session_id='private')
        for ctx in (patch.dict(os.environ, {'PIRTEN_API_KEY': 'test', 'MAXLEAN_API_KEY': 'other',
                                            'GITHUB_TOKEN': 'unrelated'}, clear=True),
                    patch.object(maxlean_mcp, 'available', return_value=True),
                    patch.object(maxlean_mcp, 'default_client', return_value=self.client),
                    patch.dict(desk.CALLS, {}, clear=True), patch.dict(desk.TOKENS, {}, clear=True),
                    patch.dict(desk.COOLDOWN, {}, clear=True)):
            ctx.start()
            self.addCleanup(ctx.stop)
        self.tools = bridge.LeanTools(self.client, time.time() + 40)
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def post(self, url, token, msg, origin=None):
        headers = {'Authorization': 'Bearer ' + token, 'Content-Type': 'application/json'}
        if origin:
            headers['Origin'] = origin
        req = urllib.request.Request(url, data=json.dumps(dict(jsonrpc='2.0', **msg)).encode(), headers=headers)
        with self.opener.open(req, timeout=3) as reply:
            return json.load(reply) if reply.status == 200 else reply.status

    def test_compact_and_full_mathlib_signatures_reach_the_writer(self):
        names = ['Finset.map_subset_map', 'SimpleGraph.comap_adj', 'Finset.map_equiv_surjective']
        self.client.search.return_value = dict(batch=[
            dict(query=names[0], name=names[0], found=True, sig='map signature', trace='private'),
            dict(query=names[1], name=names[1], found=True, sig='short', signature='full signature'),
            dict(query=names[2], name='Finset.equivMap_symm_apply', found=True,
                 resolved_from='fuzzy_fallback', sig='different declaration'),
        ])
        result = json.loads(self.tools.invoke('mathlib_search', dict(names=names)))
        self.assertEqual([row['signature'] for row in result],
                         ['map signature', 'full signature', 'different declaration'])
        self.assertEqual(result[2]['resolved_from'], 'fuzzy_fallback')
        self.assertNotEqual(result[2]['query'], result[2]['name'])
        self.assertNotIn('private', str(result))

    def test_proof_check_is_read_only_and_bound_to_the_current_pair(self):
        args = dict(code='import Mathlib\ntheorem solution : Audit.A12.claim_7 ↔ Audit.A12s7.claim_1 := by rfl')
        with self.assertRaises(ValueError):
            self.tools.invoke('equiv_check', args)
        with patch.dict(os.environ, LEAN_LSP='1'):
            with self.assertRaises(ValueError):
                bridge.LeanTools(self.client, time.time() + 40, 'A12.claim_7/../A14')
            tools = bridge.LeanTools(self.client, time.time() + 40, 'A12.claim_7')
            self.assertEqual(tools.tools[-1]['name'], 'equiv_check')
            with self.assertRaises(ValueError):
                tools.invoke('equiv_check', dict(args, module='Audit.A14'))
            with patch.object(bridge.lean_check, 'check_solution', return_value=dict(
                    ok=False, fault=False, errors=['bad proof'], source='private')) as check:
                for _ in range(2):
                    reply = json.loads(tools.invoke('equiv_check', args))
                    self.assertEqual(reply, dict(ok=False, errors=['bad proof'], verdict='rejected'))
                check.assert_called_once_with('12s7', 'Audit.A12.claim_7 ↔ Audit.A12s7.claim_1',
                                              args['code'], ('Audit.A12', 'Audit.A12s7'),
                                              maxlean=True, deadline=check.call_args.kwargs['deadline'])
                self.assertLessEqual(check.call_args.kwargs['deadline'], tools.deadline)
            self.assertEqual(tools.calls, {'equiv_check': 1, 'equiv_rejected': 1})
            for code in ['import Audit.A14', '#eval IO.println "disallowed"', 'axiom cheat : False']:
                reply = json.loads(tools.invoke('equiv_check', dict(code='import Mathlib\n' + code)))
                self.assertFalse(reply['ok'])
                self.assertTrue(reply['errors'])

    def test_live_proof_budget_on_cached_result_and_error(self):
        tools = bridge.LeanTools(self.client, 2000, 'A12.claim_7')
        query = dict(method='tools/call', params=dict(name='mathlib_search', arguments=dict(names=['Real.sqrt'])))
        with patch.object(time, 'time', return_value=1100):
            first = tools.rpc(query)['result']['content']
            self.assertEqual(json.loads(first[1]['text']), dict(seconds_left=900, checks_left=5))
        with patch.object(time, 'time', return_value=1910):
            cached = tools.rpc(query)['result']['content']
            self.assertEqual(first[0], cached[0])
            self.assertEqual(json.loads(cached[1]['text']), dict(seconds_left=90, checks_left=5))
        with patch.object(time, 'time', return_value=2001):
            error = tools.rpc(dict(method='tools/call', params={}))['result']
            self.assertTrue(error['isError'])
            self.assertEqual(json.loads(error['content'][1]['text']), dict(seconds_left=0, checks_left=5))
        self.client.search.assert_called_once()
        self.assertEqual(len(self.tools.rpc(query)['result']['content']), 1)

    def test_proof_verdict_and_live_budget_survive_long_errors_and_cache(self):
        tools = bridge.LeanTools(self.client, 2000, 'A12.claim_7')
        def request(code):
            result = tools.rpc(dict(method='tools/call', params=dict(
                name='equiv_check', arguments=dict(code=code))))['result']
            self.assertEqual(len(result['content']), 1)
            return result, json.loads(result['content'][0]['text'])

        with patch.dict(os.environ, LEAN_LSP='0'), patch.object(time, 'time', return_value=1100) as now, \
                patch.object(bridge.lean_check, 'check_solution', side_effect=[
                    dict(ok=False, errors=['\x01' * 10000] * 10, source='hidden'),
                    dict(ok=True, errors=[]), dict(ok=False, fault=True, errors=['private']),
                    dict(ok=True, errors=['contradiction']), dict(errors=[]), dict(ok=False, errors=[])]) as check:
            result, rejected = request('bad')
            self.assertEqual(rejected['verdict'], 'rejected')
            self.assertEqual(rejected['seconds_left'], 900)
            self.assertNotIn('hidden', str(result))
            self.assertEqual(len(rejected['errors']), 5)
            now.return_value = 1200
            _, cached = request('bad')
            self.assertEqual(cached['seconds_left'], 800)
            self.assertEqual(cached['checks_left'], 5)
            self.assertEqual(check.call_count, 1)
            _, good = request('good')
            self.assertEqual(good, dict(ok=True, errors=[], verdict='passed', seconds_left=800, checks_left=4))
            for code in ('offline', 'ambiguous', 'missing', 'empty'):
                result, unknown = request(code)
                self.assertTrue(result['isError'])
                self.assertEqual(unknown['verdict'], 'unavailable')
                self.assertNotIn('ok', unknown)
                self.assertNotIn('private', str(result))
        self.assertEqual(tools.calls, dict(equiv_check=2, equiv_passed=1, equiv_rejected=1, equiv_unavailable=4))

    def test_only_completed_valid_assigned_proofs_are_kept(self):
        seen = []
        with patch.dict(os.environ, LEAN_LSP='1'), patch.object(bridge.lean_check, 'check_solution',
                side_effect=[dict(ok=False, errors=['bad']), dict(ok=True, errors=[]), dict(ok=True, errors=[])]):
            tool = bridge.LeanTools(self.client, time.time() + 50, 'A12.claim_7', on_verified=seen.append)
            for src in ('broken', 'exact candidate', '```'):
                tool.invoke('equiv_check', dict(code=src))
        self.assertEqual(seen, ['exact candidate'])

    def test_proof_fallback_is_reserved_for_outages_and_never_writes(self):
        args = dict(code='import Mathlib\ntheorem solution : True := trivial')
        with patch.dict(os.environ, LEAN_LSP='1'), patch.object(bridge.lean_check, 'check_solution', side_effect=[
                dict(ok=False, fault=True), dict(ok=True, fault=False, errors=[]),
        ]) as check:
            tools = bridge.LeanTools(self.client, time.time() + 40, 'A12.claim_7')
            self.assertTrue(json.loads(tools.invoke('equiv_check', args))['ok'])
            self.assertTrue(check.call_args_list[0].kwargs['maxlean'])
            self.assertTrue(check.call_args_list[1].kwargs['lsp_only'])
        with patch.dict(os.environ, LEAN_LSP='0'), patch.object(bridge.lean_check, 'check_solution',
                                                               return_value=dict(ok=False, fault=True)) as check:
            tools = bridge.LeanTools(self.client, time.time() + 40, 'A12.claim_7')
            with self.assertRaises(ValueError):
                tools.invoke('equiv_check', args)
            check.assert_called_once()
            self.assertTrue(check.call_args.kwargs['maxlean'])

    def test_cloud_timeout_still_leaves_time_to_check_the_same_proof(self):
        src = 'import Mathlib\ntheorem solution : True := trivial'
        recovery = dict(ok=True, fault=False, errors=[])
        request = dict(method='tools/call', params=dict(name='equiv_check', arguments=dict(code=src)))
        for turn, expected in [(900, 30), (40, 17.5)]:
            with self.subTest(turn=turn), patch.dict(os.environ, LEAN_LSP='1'), \
                    patch.object(time, 'time', return_value=1000) as clock:
                verified = []
                tools = bridge.LeanTools(self.client, 1000 + turn, 'A12.claim_7', on_verified=verified.append)

                def check(*args, **kw):
                    self.assertEqual(args, ('12s7', 'Audit.A12.claim_7 ↔ Audit.A12s7.claim_1',
                                            src, ('Audit.A12', 'Audit.A12s7')))
                    if kw.get('maxlean'):
                        self.assertEqual(kw['deadline'], 1000 + expected)
                        clock.return_value = kw['deadline']
                        return dict(ok=False, fault=True, errors=['connection timeout'])
                    self.assertTrue(kw['lsp_only'])
                    self.assertEqual(kw['lsp_timeout'], min(22, 1000 + turn - 5 - clock.return_value))
                    clock.return_value += kw['lsp_timeout']
                    return recovery

                with patch.object(bridge.lean_check, 'check_solution', side_effect=check) as run:
                    result = tools.rpc(request)['result']
                    self.assertEqual(json.loads(result['content'][0]['text'])['verdict'], 'passed')
                    self.assertLessEqual(clock.return_value, min(tools.deadline - 5, 1052))
                    self.assertEqual(tools.rpc(request)['result'], result)
                    self.assertEqual(run.call_count, 2)
                self.assertEqual(verified, [src])
                self.assertEqual(tools.remaining, 5)
                self.assertEqual(tools.calls['equiv_fallback'], 1)
                self.assertEqual(tools.calls['equiv_fallback_checked'], 1)

    def test_late_or_missing_backend_never_confirms_a_proof(self):
        with patch.dict(os.environ, LEAN_LSP='1'), patch.object(time, 'time', return_value=1000) as clock:
            verified = []
            tools = bridge.LeanTools(self.client, 1020, 'A12.claim_7', on_verified=verified.append)
            request = dict(method='tools/call', params=dict(name='equiv_check', arguments=dict(code='candidate')))

            def late(*args, **kwargs):
                clock.return_value = 1014
                return dict(ok=False, fault=True, errors=['private upstream detail'])

            with patch.object(bridge.lean_check, 'check_solution', side_effect=late) as run:
                result = tools.rpc(request)['result']
                self.assertEqual(json.loads(result['content'][0]['text'])['verdict'], 'unavailable')
                self.assertNotIn('private', str(result))
                run.assert_called_once()
                request['params']['arguments']['code'] = 'different'
                self.assertTrue(tools.rpc(request)['result']['isError'])
                run.assert_called_once()
            self.assertFalse(verified)
            self.assertEqual(tools.remaining, 5)
            self.assertNotIn('equiv_fallback', tools.calls)

    def test_session_timeout_includes_the_local_backup_only_for_assigned_proofs(self):
        for target, lsp, seconds in [('A12.claim_7', '1', 60), ('A12.claim_7', '0', 35), (None, '1', 35)]:
            with patch.dict(os.environ, LEAN_LSP=lsp), bridge.session({}, 900, target) as (config, _):
                self.assertIn(f'tool_timeout_sec = {seconds}\n', config)

    def test_local_timeout_and_rejection_are_distinct(self):
        unavailable = dict(ok=False, fault=True, errors=['private'])
        for local, expected in [(unavailable, 'unavailable'),
                                (dict(ok=False, fault=False, errors=['bad proof']), 'rejected')]:
            with self.subTest(verdict=expected), patch.dict(os.environ, LEAN_LSP='1'), \
                    patch.object(bridge.lean_check, 'check_solution', side_effect=[unavailable, local]):
                tools = bridge.LeanTools(self.client, time.time() + 900, 'A12.claim_7')
                req = dict(method='tools/call', params=dict(name='equiv_check', arguments=dict(code=CODE)))
                result = tools.rpc(req)['result']
                self.assertEqual(json.loads(result['content'][0]['text'])['verdict'], expected)
                self.assertNotIn('private', str(result))
                self.assertEqual(tools.calls['equiv_fallback'], 1)
                self.assertEqual(tools.calls.get('equiv_fallback_checked', 0), int(expected == 'rejected'))

    def test_queued_proof_cannot_restart_the_tool_clock(self):
        with patch.dict(os.environ, LEAN_LSP='1'), patch.object(time, 'time', return_value=1000) as clock, \
                patch.object(bridge.lean_check, 'check_solution') as check:
            tools = bridge.LeanTools(self.client, 1900, 'A12.claim_7')
            with patch.object(tools, 'lock') as lock:
                lock.__enter__.side_effect = lambda: setattr(clock, 'return_value', 1054)
                with self.assertRaises(ValueError):
                    tools.invoke('equiv_check', dict(code=CODE))
            check.assert_not_called()
            self.assertEqual(tools.remaining, 6)

    def test_missing_lsp_never_enables_file_builds(self):
        with patch.dict(os.environ, LEAN_LSP='0'), patch.object(maxlean_mcp, 'available', return_value=False):
            tools = bridge.LeanTools(self.client, time.time() + 40, 'A12.claim_7')
            self.assertEqual(tools.tools, bridge.TOOLS)
            with self.assertRaises(ValueError):
                tools.invoke('equiv_check', dict(code='theorem solution : True := trivial'))

    def test_public_disconnect_opens_only_the_assigned_proof_after_lsp_preflight(self):
        self.client.public_network_backoff.return_value = True
        env = {}
        with patch.dict(os.environ, LEAN_LSP='1', LEAN_SANDBOX='isolated'), \
                patch.object(maxlean_mcp, 'available', return_value=False), \
                patch.object(maxlean_mcp, 'configured', return_value=True), \
                patch.object(bridge.lean_check, '_inline_audit_blocks', return_value='-- pair') as inline, \
                patch.object(bridge.lean_check, '_lsp_check_body',
                             return_value=(True, [], PAIR, False)) as check, \
                bridge.session(env, 60, 'A12.claim_7') as (cfg, calls):
            self.assertIn('enabled_tools = ["equiv_check"]', cfg)
            self.assertEqual(calls, {'lsp_preflight': 1})
            self.assertEqual(inline.call_args.args[0], ('Audit.A12', 'Audit.A12s7'))
            self.assertIn('#check ((Audit.A12.claim_7 ↔ Audit.A12s7.claim_1) : Prop)', check.call_args.args[0])
            self.assertLessEqual(check.call_args.kwargs['timeout'], 15)
            self.client.check.assert_not_called()
            self.client.search.assert_not_called()

    def test_new_equivalence_requires_sandbox_and_a_recognized_result(self):
        self.client.public_network_backoff.return_value = True
        env = {}
        with patch.dict(os.environ, LEAN_LSP='1'), patch.object(maxlean_mcp, 'available', return_value=False), \
                patch.object(maxlean_mcp, 'configured', return_value=True), \
                patch.object(bridge.lean_check, '_inline_audit_blocks', return_value='-- pair') as inline, \
                patch.object(bridge.lean_check, '_lsp_check_body') as check:
            with bridge.session(env, 60, 'A12.claim_7') as value:
                self.assertEqual(value, ('', {}))
            inline.assert_not_called()
            with patch.dict(os.environ, LEAN_SANDBOX='isolated'):
                for reply in [None, (True, [], '', False), (False, ['error'], '', False),
                              (True, [], 'Audit.A12.claim_7 : Prop', False), (True, [], PAIR, True)]:
                    check.return_value = reply
                    with bridge.session(env, 60, 'A12.claim_7') as value:
                        self.assertEqual(value, ('', {}))
                check.return_value = (True, [], PAIR, False)
                self.client.public_network_backoff.side_effect = [True, False]
                with bridge.session(env, 60, 'A12.claim_7') as value:
                    self.assertEqual(value, ('', {}))
            self.assertEqual(env, {})

    def test_lsp_queue_wait_does_not_exceed_tool_budget(self):
        pool = bridge.lean_check._LeanLspPool(1)
        worker = pool.q.get_nowait()
        with patch.object(worker, 'check_body') as run:
            self.assertIsNone(pool.check_body('example : True := trivial', timeout=0.01))
            pool.q.put(worker)
            self.assertIsNone(pool.check_body('example : True := trivial', timeout=0))
            run.assert_not_called()
            self.assertIs(pool.q.get_nowait(), worker)

    def test_cooldown_only_allows_continuing_an_existing_assigned_proof(self):
        env = {}
        with patch.dict(os.environ, LEAN_LSP='1'), patch.object(maxlean_mcp, 'available', return_value=False), \
                patch.object(maxlean_mcp, 'configured', return_value=True):
            for target, resume in [(None, True), ('A12.claim_7', False)]:
                with bridge.session(env, 60, target, resume=resume) as value:
                    self.assertEqual(value, ('', {}))
            self.assertEqual(env, {})
            with patch.dict(os.environ, LEAN_LSP='0'), bridge.session(env, 60, 'A12.claim_7', resume=True) as value:
                self.assertEqual(value, ('', {}))
            with bridge.session(env, 60, 'A12.claim_7', resume=True) as (cfg, calls):
                self.assertIn('enabled_tools = ["equiv_check"]', cfg)
                url = re.search(r'url = "(http://127\.0\.0\.1:[0-9]+/mcp)"', cfg)[1]
                def call(name, args):
                    return self.post(url, env['PAD_LEAN_LOCAL_TOKEN'], dict(
                        id=1, method='tools/call', params=dict(name=name, arguments=args)))['result']
                self.assertTrue(call('mathlib_search', dict(names=['Nat.add_comm']))['isError'])
                self.client.search.assert_not_called()
                with patch.object(bridge.lean_check, 'check_solution', return_value=dict(
                        ok=False, fault=False, errors=['type mismatch'])) as check:
                    data = call('equiv_check', dict(code=CODE))
                    self.assertIn('type mismatch', data['content'][0]['text'])
                    self.assertTrue(check.call_args.kwargs['lsp_only'])
                    self.assertEqual(check.call_args.args[1], 'Audit.A12.claim_7 ↔ Audit.A12s7.claim_1')
                    with patch.object(maxlean_mcp, 'available', return_value=True):
                        call('equiv_check', dict(code=CODE + '\n'))
                    self.assertTrue(check.call_args.kwargs['maxlean'])
                self.assertEqual(calls, {'equiv_check': 2, 'equiv_rejected': 2})

    def test_codex_uses_isolated_tools_and_reports_only_completed_calls(self):
        def run(cmd, **kw):
            env = kw['env']
            config = (Path(env['CODEX_HOME']) / 'config.toml').read_text()
            url = re.search(r'url = "(http://127\.0\.0\.1:[0-9]+/mcp)"', config)[1]
            token = env['PAD_LEAN_LOCAL_TOKEN']
            self.assertNotIn(token, config)
            self.assertNotIn('GITHUB_TOKEN', env)
            self.assertNotIn('MAXLEAN_API_KEY', env)
            self.assertIn('shell_tool = false', config)
            self.assertIn('read-only', cmd)
            with self.assertRaises(urllib.error.HTTPError) as bad:
                self.post(url, 'wrong', dict(id=0, method='tools/list'))
            self.assertEqual(bad.exception.code, 403)
            bad.exception.close()
            with self.assertRaises(urllib.error.HTTPError) as cross:
                self.post(url, token, dict(id=0, method='tools/list'), origin='https://example.com')
            self.assertEqual(cross.exception.code, 403)
            cross.exception.close()
            init = self.post(url, token, dict(id=1, method='initialize', params=dict(protocolVersion='2025-06-18')))
            self.assertEqual(init['result']['capabilities'], {'tools': {}})
            self.assertEqual(self.post(url, token, dict(method='notifications/initialized')), 202)
            offered = self.post(url, token, dict(id=2, method='tools/list'))['result']['tools']
            self.assertEqual([x['name'] for x in offered], ['mathlib_search', 'lean_check'])
            for name, args in [('mathlib_search', dict(names=['Real.sqrt'])), ('lean_check', dict(code=CODE)),
                               ('lean_check', dict(code=CODE))]:
                v = self.post(url, token, dict(id=3, method='tools/call', params=dict(name=name, arguments=args)))
                self.assertNotIn('private', str(v))
                self.assertFalse(v['result'].get('isError'))
            Path(cmd[cmd.index('--output-last-message') + 1]).write_text('draft')
            self.last = url, token
            event = dict(type='turn.completed', usage=dict(input_tokens=5, output_tokens=4))
            start = dict(type='thread.started', thread_id='aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee')
            return subprocess.CompletedProcess(cmd, 0, json.dumps(start) + '\n' + json.dumps(event), '')
        with patch.object(subprocess, 'run', side_effect=run), patch.object(desk, 'DEAD', set()), \
                patch.dict(os.environ, PIRTEN_PROJECT='second:fixture:v1'), pirten.coding_batch():
            ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'second', 'fixture', 'v1')
            self.assertEqual(ask('formalise'), 'draft')
        with self.assertRaises(urllib.error.URLError):
            self.post(*self.last, dict(id=4, method='ping'))
        self.assertEqual(desk.CALLS, {'pirten': 1, 'pirten_project': 1, 'pirten_lean_check': 1, 'pirten_mathlib_search': 1})
        self.client.check.assert_called_once()
        self.client.search.assert_called_once()
        self.client.workspace_open.assert_not_called()

    def test_bad_inputs_never_reach_maxlean(self):
        for name, args in [('lean_check', dict(code=CODE, file='/etc/passwd')), ('lean_check', dict(code='import IO')),
                           ('lean_check', dict(code=CODE + '\n#eval 3')), ('workspace_open', {}),
                           ('mathlib_search', dict(names=['https://example.com'])), ('mathlib_search', dict(names=['n'] * 21))]:
            r = self.tools.rpc(dict(method='tools/call', params=dict(name=name, arguments=args)))
            self.assertTrue(r['result']['isError'])
        self.client.check.assert_not_called()
        self.client.search.assert_not_called()
        self.assertFalse(self.tools.calls)

    def test_deadlines_and_upstream_errors_do_not_publish_or_repeat_indefinitely(self):
        self.tools.deadline = time.time()
        with self.assertRaises(ValueError):
            self.tools.invoke('lean_check', dict(code=CODE))
        self.tools.deadline += 60
        self.client.check.side_effect = RuntimeError('sensitive upstream detail')
        for _ in range(10):
            r = self.tools.rpc(dict(method='tools/call', params=dict(name='lean_check', arguments=dict(code=CODE))))
            self.assertTrue(r['result']['isError'])
            self.assertNotIn('sensitive', str(r))
        self.assertEqual(self.client.check.call_count, 6)
        self.assertFalse(self.tools.calls)

    def test_optional_server_falls_back_without_changing_env(self):
        env = {}
        with patch.object(bridge, 'ThreadingHTTPServer', side_effect=OSError()), bridge.session(env, 60) as value:
            self.assertEqual(value, ('', {}))
        with patch.dict(os.environ, {'PIRTEN_LEAN_TOOLS': '0'}), bridge.session(env, 60) as value:
            self.assertEqual(value, ('', {}))
        self.assertEqual(env, {})
