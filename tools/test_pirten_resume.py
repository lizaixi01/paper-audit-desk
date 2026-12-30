"""单路观察只允许接着仍在本机的原会话做一次，所有用例均为离线。"""
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import time
import unittest
from unittest.mock import patch

import pirten
import pirten_lean

THREAD = 'aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee'
OTHER = '11111111-bbbb-cccc-dddd-eeeeeeeeeeee'
LOST = 'stream disconnected before completion: stream closed before response.completed'


def event(kind, **fields):
    return dict(type=kind, **fields)


def lines(events):
    return ''.join(json.dumps(item) + '\n' for item in events)


def history(prompt):
    now = int(time.time())
    return [
        event('session_meta', payload=dict(id=THREAD, model_provider='pirten')),
        event('event_msg', payload=event('task_started', turn_id='one', started_at=now)),
        event('event_msg', payload=event('task_complete', turn_id='one', last_agent_message='done')),
        event('event_msg', payload=event('task_started', turn_id='two', started_at=now)),
        event('response_item', payload=event('message', role='user', content=[dict(type='input_text', text=prompt)])),
        event('response_item', payload=event('custom_tool_call', call_id='t1')),
        event('response_item', payload=event('custom_tool_call_output', call_id='t1', output='rejected')),
        event('response_item', payload=event('additional_tools')),
        event('world_state', payload={}),
        event('event_msg', payload=event('token_count', info=dict(last_token_usage=dict(total_tokens=1234)))),
        event('event_msg', payload=event('task_complete', turn_id='two', completed_at=now,
                                         error=dict(message=LOST, codex_error_info='other'))),
    ]


class ResumeTest(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, dict(PIRTEN_API_KEY='test-only', PIRTEN_PROJECT='equiv:2401.00001:v1',
                                          PIRTEN_RESUME_ON_DISCONNECT='1'), clear=True)
        env.start()
        self.addCleanup(env.stop)
        self.tool = dict(id='item_0', type='mcp_tool_call', server='maxlean', tool='equiv_check')
        self.errors = [event('error', message=LOST), event('turn.failed', error=dict(message=LOST))]
        self.mutate = lambda h: None
        self.err = ''
        self.disconnect = {2}
        self.cmds = []
        bridge = patch.object(pirten_lean, 'session', side_effect=lambda *a, **kw: nullcontext(('# test', {})))
        self.bridge = bridge.start()
        self.addCleanup(bridge.stop)
        cli = patch.object(subprocess, 'run', side_effect=self.cli)
        cli.start()
        self.addCleanup(cli.stop)

    def cli(self, cmd, **kw):
        self.cmds.append((cmd, kw))
        n = len(self.cmds)
        home = Path(kw['env']['CODEX_HOME'])
        reply = home / 'reply'
        self.assertFalse(reply.exists())
        events = [event('thread.started', thread_id=THREAD), event('turn.started')]
        if n in self.disconnect:
            rollout = home / 'sessions' / ('rollout-fixture-' + THREAD + '.jsonl')
            rollout.parent.mkdir(exist_ok=True)
            rows = history(kw['input'])
            self.mutate(rows)
            rollout.write_text(lines(rows))
            reply.write_text('')
            events.extend([event('item.started', item=dict(self.tool, status='in_progress')),
                           event('item.completed', item=dict(self.tool, status='completed', result={'content': ['ok']}))])
            return subprocess.CompletedProcess(cmd, 1, lines(events + self.errors), self.err)
        reply.write_text('done')
        events.append(event('turn.completed', usage=dict(input_tokens=8*n, output_tokens=3*n)))
        return subprocess.CompletedProcess(cmd, 0, lines(events), '')

    def ask(self, prompt, timeout=850):
        def do(text):
            return pirten.complete(text, model=pirten.MODEL, effort='high', timeout=timeout)
        ask, = pirten.coding_asks([do], 'equiv', '2401.00001', 'v1', target='A12.claim_2')
        return ask(prompt)

    def test_only_one_resume_keeps_the_same_budget_tools_and_history(self):
        with pirten.coding_batch():
            self.ask('first')
            answer, totals = self.ask('second-private')
            self.assertEqual(answer, 'done')
            self.assertEqual((pirten.starts(), pirten.peak(), self.bridge.call_count), (3, 1, 2))
            self.assertEqual((totals['prompt_tokens'], totals['completion_tokens']), (16, 6))
            self.assertTrue(totals['continued'])
            before, after = self.cmds[1:]
            self.assertEqual(before[0], after[0])
            self.assertIn('resume', after[0])
            self.assertEqual(after[0][-2:], [THREAD, '-'])
            self.assertEqual(before[1]['env'], after[1]['env'])
            self.assertLess(after[1]['timeout'], before[1]['timeout'])
            self.assertNotIn('second-private', after[1]['input'])
            self.assertIn('A12.claim_2', after[1]['input'])
            self.assertNotIn('second-private', pirten.handoff([]))
            self.assertIn('原会话续做 1 次', pirten.handoff([]))
            with self.assertRaises(pirten.Deferred):
                self.ask('second-private')
            self.disconnect.add(4)
            with self.assertRaises(pirten.ClientFailure):
                self.ask('third')
            self.assertEqual(len(self.cmds), 4)

    def test_stop_after_another_interruption(self):
        self.disconnect.add(3)
        with pirten.coding_batch():
            self.ask('first')
            with self.assertRaises(pirten.ClientFailure):
                self.ask('second')
            with self.assertRaises(pirten.Deferred):
                self.ask('third')
            self.assertEqual(len(self.cmds), 3)
            self.assertIn('客户端中断', pirten.handoff([]))

    def test_refuse_ambiguous_or_expired_history(self):
        for label, change in [
                ('thread', lambda h: h[0]['payload'].update(id=OTHER)),
                ('stale', lambda h: h[-1]['payload'].update(completed_at=int(time.time()) - 7200)),
                ('old input', lambda h: h[4]['payload']['content'][0].update(text='different')),
                ('missing output', lambda h: h.pop(6)),
                ('wrong output', lambda h: h[6]['payload'].update(call_id='t2')),
                ('unfinished tool', lambda h: h[5]['payload'].update(status='in_progress')),
                ('mismatched type', lambda h: h[6]['payload'].update(type='function_call_output')),
                ('duplicate', lambda h: h.insert(7, h[5])),
                ('wrong provider', lambda h: h[0]['payload'].update(model_provider='other')),
                ('unrecognized tool', lambda h: h.insert(7, event('response_item', payload=event('other_call')))),
                ('partial', lambda h: h.pop()),
                ('invalid', lambda h: h.insert(5, None)),
                ('assistant finished', lambda h: h[-1]['payload'].update(last_agent_message='done')),
                ('closed', lambda h: h[-1]['payload'].pop('error')),
                ('other turn', lambda h: h[-1]['payload'].update(turn_id='old')),
                ('quota', lambda h: h[-1]['payload']['error'].update(message=LOST + ' HTTP 429')),
                ('context', lambda h: h[-2]['payload']['info']['last_token_usage'].update(total_tokens=180000)),
                ('no usage', lambda h: h.pop(-2))]:
            with self.subTest(label=label), pirten.coding_batch():
                self.cmds.clear()
                self.mutate = change
                self.ask('first')
                with self.assertRaises(pirten.ClientFailure):
                    self.ask('next')
                self.assertEqual(len(self.cmds), 2)

    def test_no_fresh_session_or_cli_replay(self):
        for label in ('disabled', 'trial', 'short', 'first', 'mixed', 'missing tool', 'error', 'quota', 'timeout', 'bad id'):
            with self.subTest(label=label), pirten.coding_batch(), patch.dict(os.environ):
                self.cmds.clear()
                self.disconnect = {1 if label == 'first' else 2}
                if label == 'disabled':
                    del os.environ['PIRTEN_RESUME_ON_DISCONNECT']
                if label == 'trial':
                    os.environ['PIRTEN_TRIAL'] = '1'
                if label == 'mixed':
                    os.environ['PIRTEN_PROJECT'] += ',equiv:2401.00002:v1'
                self.err = {'error': 'HTTP 503', 'quota': 'HTTP 401 / HTTP 429 daily quota',
                            'timeout': 'timed out'}.get(label, '')
                extra = {'missing tool': [event('item.started', item={**self.tool, 'id': 'open'})],
                         'bad id': [event('thread.started', thread_id=OTHER)]}.get(label, [])
                with patch.object(self, 'errors', extra + self.errors):
                    if label != 'first':
                        self.ask('first')
                    with self.assertRaises(pirten.RateLimited if label == 'quota' else pirten.ClientFailure):
                        self.ask('next', timeout=50 if label == 'short' else 850)
                    self.assertEqual(len(self.cmds), min(self.disconnect))

    def test_stop_if_interrupted_work_reached_handoff(self):
        with pirten.coding_batch():
            self.ask('first')
            state = next(iter(pirten._batch.get().projects.values())).progress
            state.steps = 77
            with self.assertRaises(pirten.ClientFailure):
                self.ask('next')
            self.assertEqual(len(self.cmds), 2)
            self.assertEqual(state.steps, 78)

    def test_explicit_rate_limit_beats_even_a_late_completion(self):
        def late(cmd, **kw):
            output = self.cli(cmd, **kw)
            output.stderr = 'HTTP 429 daily quota'
            return output

        with pirten.coding_batch(), patch.object(subprocess, 'run', side_effect=late):
            with self.assertRaises(pirten.RateLimited):
                self.ask('first')
            with self.assertRaises(pirten.Deferred):
                self.ask('next')
            self.assertEqual(len(self.cmds), 1)
