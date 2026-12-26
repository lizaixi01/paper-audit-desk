import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

import ai_desk as desk
import pirten


class PirtenTests(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, dict(PIRTEN_API_KEY='test-only', GITHUB_TOKEN='not-for-child',
                                          BACKUP_API_KEY='other', PIRTEN_SLOTS='1'), clear=True)
        env.start()
        self.addCleanup(env.stop)
        desk.reset_providers()
        self.addCleanup(desk.reset_providers)
        for d in (desk.TOKENS, desk.CALLS):
            ctx = patch.dict(d, {}, clear=True)
            ctx.start()
            self.addCleanup(ctx.stop)

    def test_isolated_cli_and_accounting(self):
        def run(cmd, **kw):
            self.assertEqual(cmd[:2], ['codex', 'exec'])
            self.assertIn('--ephemeral', cmd)
            self.assertIn('read-only', cmd)
            self.assertEqual(kw['input'], 'prompt')
            self.assertNotIn('prompt', cmd)
            self.assertNotIn('test-only', cmd)
            self.assertNotIn('GITHUB_TOKEN', kw['env'])
            self.assertNotIn('BACKUP_API_KEY', kw['env'])
            self.assertEqual(list(kw['cwd'].iterdir()), [])
            cfg = (Path(kw['env']['CODEX_HOME']) / 'config.toml').read_text()
            self.assertIn('shell_tool = false', cfg)
            self.assertNotIn('test-only', cfg)
            Path(cmd[cmd.index('--output-last-message') + 1]).write_text('answer')
            event = dict(type='turn.completed', usage=dict(input_tokens=11, output_tokens=3))
            return subprocess.CompletedProcess(cmd, 0, json.dumps(event), '')
        with patch.object(subprocess, 'run', run):
            self.assertEqual(desk.review_llm('prompt'), 'answer')
        self.assertEqual(desk.TOKENS['pirten']['completion'], 3)
        self.assertEqual(desk.TOKENS['pirten']['prompt'], 11)
        self.assertEqual(desk.CALLS['pirten'], 1)
        self.assertEqual(desk._TLS.last_call['provider'], 'pirten')

    def test_no_key_no_change(self):
        del os.environ['PIRTEN_API_KEY']
        self.assertNotIn('pirten', desk._free_rotation())
        self.assertFalse(desk.configured('pirten'))

    def test_no_same_family_vote(self):
        _, options = desk._second_candidates(dict(provider='free', model='openai/gpt-6.3-astra'))
        self.assertNotIn('pirten', options)
        _, options = desk._second_candidates(dict(provider='strong', model='qwen4-max'))
        self.assertIn('pirten', options)

    def test_failure_redacted_and_cooled(self):
        failed = subprocess.CompletedProcess([], 1, '', 'HTTP 429 test-only')
        with patch.object(subprocess, 'run', return_value=failed) as cli:
            for _ in range(2):
                with self.assertRaises(RuntimeError) as e:
                    desk.call('pirten', 'p')
                self.assertNotIn('test-only', str(e.exception))
                self.assertTrue(desk.lean_desk.transient(str(e.exception)))
            self.assertEqual(cli.call_count, 1)

    def test_auth_dead_and_fallback(self):
        failed = subprocess.CompletedProcess([], 1, '', 'HTTP 402')
        with patch.object(subprocess, 'run', return_value=failed):
            with self.assertRaises(RuntimeError):
                desk.call('pirten', 'p')
        self.assertIn('pirten', desk.DEAD)
        with patch.object(desk, 'call', return_value='other') as call:
            self.assertEqual(desk.llm('p'), 'other')
            self.assertNotEqual(call.call_args.args[0], 'pirten')

    def test_index_failure_is_not_acceptance(self):
        reply = dict(formalisable=True, mathlib=['Nat'], claim='x')
        with patch.object(desk, 'mathlib_names', return_value=None), patch.object(desk, '_mcp_missing_mathlib', return_value=None):
            with self.assertRaisesRegex(RuntimeError, 'Mathlib'):
                desk.screen(dict(id='2401.00001'), ask=lambda p: json.dumps(reply))

    def test_single_slot_and_trial(self):
        self.assertEqual(desk._provider_limit('pirten'), 1)
        with patch.object(desk, 'call', return_value='ok') as call:
            self.assertEqual(desk.chain(None)[0]('p'), 'ok')
            self.assertEqual(call.call_args.args[0], 'pirten')

    def test_busy_slot_queues_even_with_configured_but_broke_backups(self):
        desk.DEAD.update({'free', 'backup', 'backup_alt', 'strong', 'peer'})
        with patch.object(desk._TLS, 'deadline', time.time() + 400, create=True):
            for ask in (desk.chain(None)[0], desk.equiv_chain(None)[0], desk.equiv_chain(None, 1)[0]):
                sem = Mock()
                sem.acquire.side_effect = lambda timeout: timeout > 3
                with patch.object(desk, '_provider_sem', return_value=sem), \
                        patch.object(pirten, 'complete', return_value=('lean', {})) as cli:
                    self.assertEqual(ask('p'), 'lean')
                    self.assertEqual(cli.call_args.kwargs['timeout'], 300)
                    sem.release.assert_called_once()

    def test_cooldown_waits_once_and_preserves_round_deadline(self):
        desk.DEAD.update({'free', 'backup', 'backup_alt', 'strong', 'peer'})
        desk.COOLDOWN['pirten'] = 120
        with patch.object(desk.time, 'time', return_value=100) as clock, \
                patch.object(desk.time, 'sleep', side_effect=lambda delay: setattr(clock, 'return_value', 100 + delay)) as wait, \
                patch.object(pirten, 'complete', return_value=('ok', {})) as cli:
            with patch.object(desk._TLS, 'deadline', 110, create=True):
                with self.assertRaises(TimeoutError):
                    desk.chain(None)[0]('p')
                wait.assert_not_called()
                cli.assert_not_called()
            with patch.object(desk._TLS, 'deadline', 220, create=True):
                self.assertEqual(desk.chain(None)[0]('p'), 'ok')
                wait.assert_called_once_with(20)
                self.assertEqual(cli.call_args.kwargs['timeout'], 100)

    def test_each_screen_survives_interruption(self):
        jobs = [dict(id=f'2601.0000{i}', issue=i) for i in range(5)]
        def interrupt(p, ask):
            if p['issue'] == 4:
                raise KeyboardInterrupt
            return dict(kind='screen', paper=p['id'])
        with tempfile.TemporaryDirectory() as out, patch.object(desk, 'screens', return_value=jobs), \
                patch.object(desk.lean_desk, 'state', return_value=dict(forms={}, claims={})), \
                patch.object(desk, 'usage', return_value=None), patch.object(desk, 'screen', side_effect=interrupt):
            with self.assertRaises(KeyboardInterrupt):
                desk.sweep(out, lane='fast', workers=1, ask=lambda p: '')
            data = json.loads((Path(out) / 'ai.json').read_text())
            self.assertTrue(data['partial'])
            self.assertEqual([x['issue'] for x in data['results']], [0, 1, 2, 3])

    def test_early_screen_not_repeated(self):
        jobs = [dict(id=f'2601.0000{i}', issue=i) for i in range(4)]
        with patch.object(desk, 'screens', return_value=jobs), \
                patch.object(desk.lean_desk, 'state', return_value=dict(forms={}, claims={})), \
                patch.object(desk, 'usage', return_value=None), \
                patch.object(desk, 'screen', side_effect=lambda p, ask: dict(kind='screen', paper=p['id'])) as fn:
            r = desk.sweep(None, lane='fast', ask=lambda p: '', limits={'screen': 3})
        self.assertEqual([x['issue'] for x in r['results']], [0, 1, 2])
        self.assertEqual(fn.call_count, 3)
