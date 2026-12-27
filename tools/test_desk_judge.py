"""定性断点只补缺失输入。不能借附件改票、跳过版本关或提交自称通过的重算。"""
import json
import os
from pathlib import Path
import tempfile
from unittest.mock import patch, Mock
import unittest

import ai_desk as d
import desk_judge as j
import desk_peer
import lean_desk as l


class JudgeInputs(unittest.TestCase):
    def setUp(self):
        self.cid = 'A123.claim_1'
        self.c = dict(id=self.cid, paper='1234.56789', form='A123', user='alice', status='refuted',
                      label='Theorem 1', original='theorem', result=dict(module='Sub.S123', issue=123),
                      equiv=[dict(other='B.claim_1')])
        self.s = dict(forms={'A123': dict(version='v1', user='alice')},
                      claims={self.cid: self.c, 'B.claim_1': dict(status='second', user='bob')})
        self.source = 'Paper source text'
        self.args = dict(pid=self.c['paper'], version='v1', label=self.c['label'],
                         lean='def claim_1 : Prop := False', proof='proof', paper=self.source, main='main')
        self.first = dict(severity='minor', reason='Main proof excludes zero by (8).')
        self.script = dict(script='print("CONFIRMED")', fact='代入零，两边不等。')
        self.runner = Mock(return_value=(0, '2 > 1\nCONFIRMED'))
        for ctx in (patch.dict(os.environ, {j.VARIABLE: '', desk_peer.VARIABLE: ''}),
                    patch.dict(d.CALLS, clear=True), patch.object(d, 'judge_args', return_value=self.args),
                    patch.object(d, 'solution_source', return_value='proof'),
                    patch.dict(d._PAPER_CACHE, {(self.c['paper'], 'v1'): self.source}, clear=True),
                    patch.object(l, 'load_duties', return_value={}),
                    patch.object(d, 'llm', side_effect=RuntimeError('没有可用的模型渠道')),
                    patch.object(d, 'free_llm', side_effect=RuntimeError('没有可用的模型渠道'))):
            ctx.start()
            self.addCleanup(ctx.stop)

    def encode(self, role, reply, prompt):
        return j.encode(self.s, self.c, role, self.source, prompt, reply)

    def inputs(self, **first):
        return [self.encode('first', dict(self.first, **first), d.SEVERITY_PROMPTS[0].format(**self.args)),
                self.encode('recompute', self.script, d.recompute_prompt(self.c, self.args))]

    def stage(self, rows):
        os.environ[j.VARIABLE] = json.dumps(rows)

    def run_judge(self, latest='v1', pub=None):
        return d.judge(self.s, self.cid, latest=lambda _: latest, errata_check=lambda _: pub or {}, run=self.runner)

    def test_minor_one_vote_runs_script_and_records_with_real_model(self):
        self.stage(self.inputs())
        v = self.run_judge()
        self.runner.assert_called_once_with(self.script['script'])
        self.assertEqual(v['judge_inputs'], ['first', 'recompute'])
        self.assertTrue(v['version']['ok'] and v['recompute']['ok'])
        self.assertEqual(v['reasons'], [dict(severity='轻微', reason=self.first['reason'],
                                            provider=desk_peer.PROVIDER, model=desk_peer.MODEL)])
        self.assertFalse(l.stale_peer_reply(self.s, v))
        self.assertEqual((d.CALLS['codebuddy_judge_first'], d.CALLS['judge_script']), (1, 1))
        with patch.object(d, 'solution_source', return_value='changed'):
            self.assertTrue(l.stale_peer_reply(self.s, v))
        with patch.object(l, 'load_duties', return_value={self.cid: {}}):
            self.assertTrue(l.stale_peer_reply(self.s, v))
        with patch.dict(self.c, {'judge_held': dict(key='new', votes=[])}):
            self.assertTrue(l.stale_peer_reply(self.s, v))
        with patch.dict(self.c, {'status': 'retired'}):
            self.assertTrue(l.stale_peer_reply(self.s, v))

    def test_substantive_stops_without_independent_second_and_does_not_reroll(self):
        self.stage(self.inputs(severity='substantive'))
        with patch.object(d, 'second_opinion', side_effect=RuntimeError('缺少第二家独立模型渠道')) as second:
            v = self.run_judge()
            self.assertEqual(v['judge_inputs'], ['first'])
            self.assertEqual(v['held']['votes'][0]['severity'], '实质性')
            self.assertEqual(second.call_args.args[1]['provider'], 'codebuddy')
            self.stage(self.inputs(severity='misprint'))
            self.c['judge_held'] = v['held']
            again = self.run_judge()
            self.assertEqual(again['held'], v['held'])
            self.assertNotIn('judge_inputs', again)
        self.runner.assert_not_called()

    def test_no_reuse_across_source_prompt_model_proof_state_or_leases(self):
        first, _ = self.inputs()
        for value in ([first, first], [dict(first, key='altered')], [dict(first, model='bad')],
                      [dict(first, reply=dict(self.first, severity='misprint'))], [dict(first, provider='another')]):
            self.stage(value)
            with self.assertRaisesRegex(RuntimeError, '没有可用'):
                self.run_judge()
        self.stage([first])
        for ctx in (patch.dict(d._PAPER_CACHE, {}, clear=True),
                    patch.dict(d._PAPER_CACHE, {(self.c['paper'], 'v1'): self.source + '.'}),
                    patch.dict(self.args, {'lean': 'other'}), patch.dict(self.c['result'], {'issue': 124}),
                    patch.object(d, 'solution_source', return_value='new'),
                    patch.object(l, 'load_duties', return_value={self.cid: {}})):
            with ctx, self.assertRaisesRegex(RuntimeError, '没有可用'):
                self.run_judge()
        self.runner.assert_not_called()

    def test_program_cannot_claim_success_and_must_exit_cleanly(self):
        self.stage(self.inputs())
        for status in [(1, 'CONFIRMED'), (0, 'NOT CONFIRMED'), (-1, 'timeout'), (0, 'CONFIRMED\nerror')]:
            self.runner.return_value = status
            self.assertFalse(self.run_judge()['recompute']['ok'])
        with patch.dict(os.environ, {'LEAN_SANDBOX': ''}):
            v = d.judge(self.s, self.cid, latest=lambda _: 'v1')
            self.assertIn('沙箱', v['error'])
            self.assertIn('held', v)
        self.assertFalse(j.check('recompute', dict(self.script, ok=True)))
        self.assertFalse(j.check('recompute', dict(self.script, output='CONFIRMED')))

    def test_latest_and_journal_checked_on_real_prompts(self):
        text = 'Theorem unchanged'
        pub = dict(oa_pdf='https://example.test/paper', year=2025, doi='10.1000/test')
        rows = self.inputs()
        rows.append(self.encode('latest', dict(unchanged=True, quote='Theorem'),
                                d.version_prompt(self.c, 'v1', 'v2', text)))
        rows.append(self.encode('journal', dict(unchanged=False, quote='corrected'),
                                d.journal_prompt(self.c, 'v1', pub, 'corrected in journal')))
        self.stage(rows)
        with patch.object(d, 'paper_source', return_value=text), patch.object(
                d, '_fetch_open_text', return_value='corrected in journal'):
            v = self.run_judge('v2', pub)
            self.assertEqual(v['judge_inputs'], ['first', 'latest', 'journal', 'recompute'])
            self.assertFalse(v['version']['ok'])
            self.assertIn('10.1000/test', v['version']['corrected_in'])
        with patch.object(d, 'paper_source', return_value='changed'):
            self.assertIn('held', self.run_judge('v2', pub))
        result = self.run_judge(pub={'errata': [{'title': 'correction'}]})
        self.assertTrue(result['version']['erratum_pending'])
        self.assertFalse(result['version']['ok'])

    def test_bad_config_and_bad_replies(self):
        for raw in ('not-json', '{}', 'z1:***', '[{"role":[]}]'):
            os.environ[j.VARIABLE] = raw
            self.assertEqual(j.rows(), {})
        for role, reply in [('first', {}), ('first', dict(self.first, severity='unknown')),
                            ('latest', dict(unchanged='true', quote='x')), ('journal', dict(unchanged=True, quote='')),
                            ('recompute', dict(self.script, fact='x'*301)), ('recompute', dict(self.script, script=''))]:
            self.assertFalse(j.check(role, reply))
        with self.assertRaises(ValueError):
            j.encode(self.s, self.c, 'first', 'x'*d.SOURCE_LIMIT, 'p', self.first)

    def test_cli_check_never_calls_model_twice(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(l, 'state', return_value=self.s), patch.object(
                d, 'todo', return_value=[[], [], [self.c]]), patch.object(
                desk_peer, 'request_codebuddy', return_value=self.first) as api:
            out = Path(tmp) / 'candidate.json'
            args = [self.cid, '--out', str(out)]
            self.assertEqual(j.main(['prepare', *args]), 0)
            self.assertEqual(j.main(['prepare', *args]), 1)
            self.assertEqual(j.main(['check', *args]), 0)
            self.assertEqual(api.call_count, 1)
            row = json.loads(out.read_text())
            row['reply']['severity'] = 'substantive'
            out.write_text(json.dumps(row))
            self.assertEqual(j.main(['check', *args]), 1)


if __name__ == '__main__':
    unittest.main()
