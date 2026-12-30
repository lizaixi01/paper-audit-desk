import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

import ai_desk as desk
import desk_screen as screen
import lean_desk


class PreparedScreens(unittest.TestCase):
    def setUp(self):
        self.jobs = [dict(status='pending', id=f'2601.0000{i}', issue=i, title='Graph bounds',
                          topic='graph', abstract='A theorem', note='', at='2026-12-20T00:00:00Z')
                     for i in range(1, 6)]
        self.p = self.jobs[-1]
        self.reply = dict(formalisable=True, claim='A graph inequality', why='proof', mathlib=['SimpleGraph'])
        self.row = screen.encode(self.p, desk.screen_prompt(self.p), self.reply)
        self.until = int(time.time()) + 1000
        env = {'PIRTEN_API_KEY': 'placeholder', screen.VARIABLE: json.dumps([self.row])}
        for ctx in (patch.dict(os.environ, env, clear=True), patch.dict(desk.CALLS, {}, clear=True),
                    patch.object(desk, 'screens', return_value=self.jobs), patch.object(desk, 'usage', return_value=None),
                    patch.object(desk.ci, 'load', side_effect=lambda name, default=None:
                                 [dict(pirten_retry_at=self.until)] if name == 'ai_usage.json' else default),
                    patch.object(lean_desk, 'state', return_value=dict(forms={}, claims={})),
                    patch.object(desk, 'mathlib_names', return_value={'SimpleGraph'}),
                    patch.object(desk, 'llm', side_effect=AssertionError('must not send'))):
            ctx.start()
            self.addCleanup(ctx.stop)
        self.addCleanup(desk.reset_providers)

    def test_no_partial_claim_can_enter_the_pool(self):
        reply = dict(self.reply, claim='前' * 300 + '重要条件')
        with self.assertRaisesRegex(ValueError, 'claim'):
            desk.screen(self.p, ask=lambda _: json.dumps(reply))
        with self.assertRaisesRegex(ValueError, 'claim'):
            desk.screen(self.p, saved=reply)
        os.environ[screen.VARIABLE] = json.dumps([dict(self.row, reply=reply)])
        self.assertFalse(screen.ready(self.jobs, desk.screen_prompt))

    def test_only_current_admin_reply(self):
        self.assertEqual(screen.ready(self.jobs, desk.screen_prompt), {5: self.reply})
        for field in ('issue', 'at', 'abstract', 'note', 'status', 'retry_at', 'id'):
            self.assertFalse(screen.ready([dict(self.p, **{field: 'changed'})], desk.screen_prompt))
        self.assertFalse(screen.ready([self.p], lambda p: 'new prompt'))
        for invalid in ('oops', 'null', '{}', '[[1]]', json.dumps([self.row] * 2),
                        json.dumps([dict(self.row, model='wrong')]),
                        json.dumps([dict(self.row, reply=dict(self.reply, formalisable='true'))]),
                        json.dumps([dict(self.row, reply=dict(self.reply, why=''))])):
            os.environ[screen.VARIABLE] = invalid
            self.assertFalse(screen.ready([self.p], desk.screen_prompt))

    def test_agy_pins_origin_reply_and_prompt_and_counts_only_screens(self):
        prompt = desk.screen_prompt(self.p)
        agy = screen.encode(self.p, prompt, self.reply, provider='agy')
        self.assertEqual(agy['model'], 'gemini-4-hydrogen-xhigh')
        self.assertNotIn('agy', desk.PROVIDERS)
        self.assertNotEqual(agy['key'], self.row['key'])
        self.assertEqual(self.row['key'], screen.digest(['screen', self.p, prompt, 'codebuddy',
                                                         screen.desk_peer.MODEL]))
        self.assertFalse(screen.matches_review(self.p, prompt + '2', agy))
        for invalid in ([dict(agy, provider='other')], [dict(agy, provider=[])],
                        [dict(agy, model='other')], [dict(agy, key=self.row['key'])],
                        [dict(agy, reply=dict(self.reply, claim='a different result'))], [self.row, agy]):
            os.environ[screen.VARIABLE] = json.dumps(invalid)
            self.assertFalse(screen.ready(self.jobs, desk.screen_prompt))
        os.environ[screen.VARIABLE] = json.dumps([agy])
        with patch.object(desk, 'mathlib_names', return_value={'Other'}):
            self.assertFalse(desk.sweep(None, lane='fast')['results'])
        batch = desk.sweep(None, lane='fast', limits={'screen': 2})
        self.assertEqual(batch['calls'].get('agy_screen'), 1)
        self.assertNotIn('codebuddy_screen', batch['calls'])
        result, = batch['results']
        self.assertTrue(result['ok'])
        self.assertEqual(result['screen_input_key'], screen.digest(self.p))
        self.assertEqual(result['model'], '')  # 物理模型字段与客户端模型互不混用。

    def test_agy_source_review_is_blind_and_keeps_candidate_disputes_offline(self):
        prompt = desk.screen_prompt(self.p)
        text = 'A strict bound.'
        full, support = screen.source_input(self.p, prompt, self.row, '2601.00005v1', text,
                                            [text], 'import Mathlib\ndef claim_1 : Prop := 1 < 2')
        self.assertNotIn(self.reply['claim'], full)
        for scope in ('paper', 'candidate', 'uncertain', None):
            answer = dict(formalisable=False, why='review', rejection_scope=scope)
            row = screen.encode(self.p, prompt, answer, support=support, provider='agy')
            os.environ[screen.VARIABLE] = json.dumps([row])
            self.assertEqual(bool(screen.ready(self.jobs, desk.screen_prompt)), scope == 'paper')
            changed = dict(support, statement_sha256='0' * 64)
            self.assertFalse(screen.matches_review(self.p, prompt, dict(row, support=changed)))
        before = dict(self.p, tries=0, outages=4, error='HTTP 429', retry_at='2026-12-20T01:00:00Z')
        after = dict(before, outages=5, retry_at='2026-12-20T02:00:00Z')
        saved = screen.encode(before, desk.screen_prompt(before), self.reply, provider='agy')
        reused = screen.revalidate(before, after, saved, desk.screen_prompt)
        self.assertEqual(reused['provider'], 'agy')
        self.assertEqual(reused['reply'], saved['reply'])
        self.assertTrue(screen.matches_review(after, desk.screen_prompt(after), reused))

    def test_prepared_when_paused_no_duplicates_across_shards(self):
        results = []
        for shard in range(2):
            batch = desk.sweep(None, lane='fast', shard=shard, shards=2, limits={'screen': 2})
            results.extend(batch['results'])
            self.assertEqual(batch['calls'].get('codebuddy_screen', 0), len(batch['results']))
        row, = results
        self.assertEqual(row['issue'], 5)
        self.assertTrue(row['ok'])
        self.assertEqual(row['screen_input_key'], screen.digest(self.p))
        with patch.object(desk.ci, 'load', return_value=[dict(self.p, abstract='changed')]), \
                patch.object(desk.ci, 'save') as save:
            self.assertEqual(lean_desk.apply_screen(row), [])
            save.assert_not_called()

    def test_local_checks_cannot_be_skipped(self):
        for names in (None, {'Other'}):
            with patch.object(desk, 'mathlib_names', return_value=names):
                self.assertFalse(desk.sweep(None, lane='fast')['results'])
        self.assertFalse(desk.sweep(None, lane='fast', limits={'screen': 0})['results'])
        self.assertFalse(desk.sweep(None, lane='fast', limits={'screen': 1})['results'])

    def test_recent_402_avoids_repeated_probes_and_preserves_queue(self):
        now = time.time()
        row = dict(at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(now)),
                   fails={'free': {'HTTP 402': 1}, 'strong': {'HTTP 429 限流': 1}},
                   pirten_retry_at=self.until)
        earlier = dict(row, at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(now - 90)))
        self.assertFalse(desk.billing_pauses([row], now))
        self.assertEqual(desk.billing_pauses([earlier, row], now), {'free'})
        self.assertFalse(desk.billing_pauses([earlier, row], now + 600))
        self.assertFalse(desk.billing_pauses([earlier, dict(row, calls={'free': 1}), row], now))
        with patch.dict(os.environ, {'FREE_API_KEY': 'placeholder'}), \
                patch.object(desk.ci, 'load', side_effect=lambda name, default=None:
                             [earlier, row] if name == 'ai_usage.json' else default):
            batch = desk.sweep(None, lane='fast')
        self.assertEqual([v['issue'] for v in batch['results']], [5])

    def test_billing_backoff_counts_rounds_and_expires_without_new_calls(self):
        now = time.time()

        def fail(age):
            return dict(at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(now-age)),
                        fails={'peer': {'HTTP 402': 3}, 'pirten': {'HTTP 402': 1}})

        self.assertFalse(desk.billing_pauses([fail(1), fail(1)], now))
        self.assertFalse(desk.billing_pauses([fail(7200), fail(5)], now))
        rows = [fail(4500), fail(3500), fail(2500), fail(900), fail(1)]
        for n, window in ((2, 600), (3, 1200), (4, 2400), (5, 3600)):
            self.assertEqual(desk.billing_pauses(rows[-n:], now + window - 3), {'peer'})
            self.assertFalse(desk.billing_pauses(rows[-n:] + [dict(at=fail(0)['at'])], now + window))
        self.assertFalse(desk.billing_pauses(rows + [dict(fail(0), calls={'peer': 1})], now))
        self.assertFalse(desk.billing_pauses(rows + [dict(fail(0), fails={'peer': {'HTTP 429': 2}})], now))

    def test_same_limits_for_queue_and_saved_answers(self):
        with patch.dict(os.environ, FREE_API_KEY='test-only'), \
                patch.object(desk, 'llm', return_value=json.dumps(self.reply)), \
                patch.object(desk.ci, 'load', side_effect=lambda name, default=None: default):
            result = desk.sweep(None, lane='fast', limits={'screen': 3})
        self.assertEqual([r['issue'] for r in result['results']], [5, 1, 2])
        self.assertEqual(result['calls']['codebuddy_screen'], 1)

    def test_round_deadline_does_not_postpone(self):
        with patch.object(desk, 'screen', side_effect=TimeoutError('已到本轮时长上限，Pirten 仍在冷却')), \
                patch.dict(os.environ, {screen.VARIABLE: ''}), \
                patch.object(desk.ci, 'load', side_effect=lambda name, default=None: default):
            self.assertFalse(desk.sweep(None, lane='fast')['results'])

    def test_cli_never_overwrites_or_resamples(self):
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print'), \
                patch.object(screen.desk_peer, 'request_codebuddy', return_value=self.reply) as run:
            out = Path(tmp) / 'prepared.json'
            args = ['5', '--out', str(out)]
            self.assertEqual(screen.main(['check', *args]), 2)
            self.assertEqual(screen.main(['review', *args]), 0)
            self.assertEqual(screen.main(['check', *args]), 0)
            self.p['note'] = 'changed'
            self.assertEqual(screen.main(['review', *args]), 2)
            self.assertEqual(json.loads(out.read_text()), self.row)
            self.assertEqual(screen.main(['review', '12', '--out', str(out)]), 2)
            run.assert_called_once()

    def agy_events(self):
        return [
            dict(event='init', conversation_id='one', init=dict(model='gemini-4-hydrogen-xhigh')),
            dict(event='step_update', step_update=dict(conversation_id='one', step_index=0,
                                                       step_type='user_input', state='DONE')),
            dict(event='step_update', step_update=dict(conversation_id='one', step_index=1, state='DONE',
                                                       step_type='agent_response', text_delta=json.dumps(self.reply))),
            dict(event='result', result=dict(conversation_id='one', status='SUCCESS', num_turns=1,
                                             response=json.dumps(self.reply)))]

    def test_agy_requires_complete_one_turn_and_no_tool_or_model_switch(self):
        def parse(events):
            return screen._agy_reply('\n'.join(map(json.dumps, events)))
        init, question, answer, end = self.agy_events()
        self.assertEqual(parse([init, question, answer, end]), self.reply)
        partial = dict(answer, step_update=dict(answer['step_update'], state='ACTIVE', text_delta=' '))
        self.assertEqual(parse([init, question, partial, answer, end]), self.reply)
        for bad in ([init, question, answer], [init, question, end, end],
                    [init, question, partial, end], [init, question, answer, answer, end],
                    [init, question, answer, init, end], [init, question, answer, end, end],
                    [dict(init, init=dict(model='wrong')), question, answer, end],
                    [init, question, answer, dict(event='tool_result'), end]):
            with self.assertRaises(ValueError):
                parse(bad)
        for update in (dict(step_type='tool_call'), dict(model='wrong'), dict(conversation_id='two'),
                       dict(step_index=3), dict(step_type='user_input'), dict(text_delta='extra')):
            added = dict(partial, step_update=dict(partial['step_update'], **update))
            with self.assertRaises(ValueError):
                parse([init, question, added, answer, end])
        for change in (dict(status='ERROR'), dict(num_turns=True), dict(num_turns=2), dict(model='other'),
                       dict(conversation_id='two'), dict(denied_actions=['shell']), dict(error='limit'),
                       dict(response='{"claim":"one","claim":"two"}'), dict(response='not JSON')):
            with self.assertRaises(ValueError):
                parse([init, question, answer, dict(end, result=dict(end['result'], **change))])

    def test_agy_cli_is_explicit_local_and_does_not_resend_after_failure(self):
        def send(args, **kwargs):
            self.assertIn('--sandbox', args)
            self.assertIn('--disable-slash-commands', args)
            self.assertEqual(args[args.index('--model') + 1], 'gemini-4-hydrogen-xhigh')
            self.assertNotIn('PIRTEN_API_KEY', kwargs['env'])
            self.assertNotIn('GITHUB_TOKEN', kwargs['env'])
            self.assertEqual(list(Path(kwargs['cwd']).iterdir()), [])
            kwargs['stdout'].write('\n'.join(map(json.dumps, events)).encode())
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print'), \
                patch.dict(os.environ, {'GITHUB_TOKEN': 'placeholder'}), \
                patch.object(screen.desk_peer, 'request_codebuddy') as other, \
                patch.object(screen.subprocess, 'run', side_effect=send) as run:
            out = Path(tmp) / 'review.json'
            args = ['5', '--out', str(out)]
            events = self.agy_events()
            self.assertEqual(screen.main(['review', *args, '--provider', 'agy']), 0)
            self.assertEqual(screen.main(['review', *args, '--provider', 'codebuddy']), 2)
            self.assertEqual(screen.main(['check', *args]), 0)
            self.assertEqual(json.loads(out.read_text())['provider'], 'agy')
            run.assert_called_once()
            events.pop()
            interrupted = Path(tmp) / 'interrupted.json'
            args = ['review', '4', '--out', str(interrupted)]
            self.assertEqual(screen.main([*args, '--provider', 'agy']), 2)
            self.assertEqual(screen.main([*args, '--provider', 'agy']), 2)
            self.assertEqual(screen.main(args), 2)
            self.assertFalse(interrupted.exists())
            self.assertEqual(run.call_count, 2)
            other.assert_not_called()

    def preflight(self):
        return dict(event='result', result=dict(
            conversation_id='', status='ERROR', response='', duration_seconds=21.2, num_turns=0,
            usage=dict(input_tokens=0, output_tokens=0, thinking_tokens=0, cache_read_tokens=0, total_tokens=0),
            error='Eligibility check failed: Get "https://www.googleapis.com/oauth2/v2/userinfo": EOF',
            finished_reason='error'))

    def fail_preflight(self, args, **kwargs):
        kwargs['stdout'].write(json.dumps(self.preflight()).encode())
        raise subprocess.CalledProcessError(1, args)

    def test_preflight_only_accepts_single_unambiguous_zero_usage_error(self):
        event = self.preflight()
        result = event['result']
        raw = json.dumps(event)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'stream'
            path.write_text(raw)
            key = screen._preflight_key(path, ['original'])
            self.assertNotEqual(key, screen._preflight_key(path, ['changed']))
            other = 'Eligibility check failed: Post "https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist": EOF'
            path.write_text(json.dumps(dict(event, result=dict(result, error=other))))
            self.assertNotEqual(key, screen._preflight_key(path, ['original']))
            bad = ['', 'null', '{}', raw + '\n' + raw, raw[:-1], '{"event":"init"}\n' + raw,
                   raw.replace('"num_turns": 0', '"num_turns": 1, "num_turns": 0'),
                   json.dumps(dict(event, extra=1))]
            for change in (dict(num_turns=False), dict(num_turns=1), dict(duration_seconds=-1),
                           dict(status='SUCCESS'), dict(conversation_id='one'), dict(finished_reason='timeout'),
                           dict(response='partial'), dict(denied_actions=['shell']), dict(usage={}),
                           dict(error='Eligibility check failed: HTTP 429'), dict(error='EOF'),
                           dict(error=other + ' quota exceeded'), dict(error='User location is not supported')):
                bad.append(json.dumps(dict(event, result=dict(result, **change))))
            for k in result['usage']:
                for n in (1, False, 0.0):
                    usage = dict(result['usage'], **{k: n})
                    bad.append(json.dumps(dict(event, result=dict(result, usage=usage))))
            for data in bad:
                path.write_text(data)
                with self.subTest(stream=data), self.assertRaises(ValueError):
                    screen._preflight_key(path, ['original'])

    def test_preflight_retry_is_explicit_bound_and_exclusive_even_if_it_also_fails(self):
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print'), \
                patch.object(screen.desk_peer, 'request_codebuddy') as other, \
                patch.object(screen.subprocess, 'run', side_effect=self.fail_preflight) as send:
            out = Path(tmp) / 'first'
            args = ['review', '5', '--out', str(out), '--provider', 'agy']
            retry = [*args, '--retry-preflight']
            self.assertEqual(screen.main(retry), 2)
            send.assert_not_called()
            self.assertEqual(screen.main(args), 2)
            record = Path(tmp) / 'first.agy-stream'
            receipt = Path(tmp) / 'first.agy-preflight'
            self.assertEqual(receipt.stat().st_mode & 0o777, 0o600)
            self.assertEqual(record.stat().st_mode & 0o777, 0o600)
            raw = record.read_bytes()
            self.assertEqual(screen.main(args), 2)
            self.assertEqual(screen.main(args[:-2]), 2)
            self.assertEqual(screen.main(['check', *args[1:-2]]), 2)
            self.assertEqual(screen.main(['review', '4', *retry[2:]]), 2)
            with patch.dict(self.p, {'outages': 1}), self.subTest('proposal'):
                self.assertEqual(screen.main(retry), 2)
            with patch.dict(screen.SCREENERS, {'agy': 'changed'}), self.subTest('model'):
                self.assertEqual(screen.main(retry), 2)
            with patch.object(screen, 'FORMAT', 'new instruction'):
                self.assertEqual(screen.main(retry), 2)
            record.write_bytes(raw + b'\n')
            self.assertEqual(screen.main(retry), 2)
            record.write_bytes(raw)
            link = Path(tmp) / 'hard-link'
            os.link(record, link)
            self.assertEqual(screen.main(retry), 2)
            link.unlink()
            out.symlink_to(link)
            self.assertEqual(screen.main(retry), 2)
            out.unlink()
            send.assert_called_once()
            self.assertEqual(screen.main(retry), 2)
            self.assertEqual(screen.main(retry), 2)
            self.assertEqual(send.call_count, 2)
            self.assertEqual(record.read_bytes(), raw)
            self.assertEqual((Path(tmp) / 'first.agy-retry-stream').read_bytes(), raw)
            other.assert_not_called()

    def test_ambiguous_exit_and_legacy_stream_do_not_authorize_retry(self):
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print'), \
                patch.object(screen.subprocess, 'run') as send:
            for i, exc in enumerate((subprocess.TimeoutExpired('agy', 930), subprocess.CalledProcessError(-15, 'agy'),
                                     None)):
                def attempt(args, **kwargs):
                    kwargs['stdout'].write(json.dumps(self.preflight()).encode())
                    if exc:
                        raise exc
                send.side_effect = attempt
                args = ['review', '5', '--out', str(Path(tmp) / str(i)), '--provider', 'agy']
                self.assertEqual(screen.main(args), 2)
                self.assertEqual(screen.main([*args, '--retry-preflight']), 2)
                self.assertEqual(send.call_count, i + 1)
            self.assertFalse(list(Path(tmp).glob('*.agy-preflight')))

    def test_preflight_source_retry_keeps_original_material_and_checker(self):
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print'), \
                patch.object(screen, 'check_statement', return_value='maxlean') as verify, \
                patch.object(screen.subprocess, 'run', side_effect=self.fail_preflight) as send:
            first, text, quotes, lean, out = (Path(tmp) / n for n in ('first', 'text', 'quotes', 'lean', 'out'))
            first.write_text(json.dumps(self.row))
            text.write_text('Introduction\nA strict bound.\n')
            quotes.write_text('["A strict bound."]')
            statement = 'import Mathlib\ndef claim_1 : Prop := 1 < 2'
            lean.write_text(statement)
            args = ['review', '5', '--out', str(out), '--previous', str(first), '--source-id', '2601.00005v1',
                    '--source', str(text), '--quotes', str(quotes), '--statement', str(lean), '--provider', 'agy']
            retry = [*args, '--retry-preflight']
            self.assertEqual(screen.main(args), 2)
            lock = Path(tmp) / 'first.source-request'
            original = lock.read_bytes()
            self.assertEqual(screen.main(args), 2)
            self.assertEqual(screen.main([*retry[:3], str(out) + '2', *retry[4:]]), 2)
            lean.write_text(statement + '0')
            self.assertEqual(screen.main(retry), 2)
            lean.write_text(statement)
            lock.write_text(json.dumps(dict(json.loads(original), statement_checker='lean_sandbox')))
            self.assertEqual(screen.main(retry), 2)
            lock.write_bytes(original)
            send.assert_called_once()
            def success(args, **kwargs):
                kwargs['stdout'].write('\n'.join(map(json.dumps, self.agy_events())).encode())
            send.side_effect = success
            self.assertEqual(screen.main(retry), 0)
            self.assertEqual(screen.main(retry), 2)
            self.assertEqual(screen.main(['check', *args[1:-2]]), 0)
            self.assertEqual(send.call_count, 2)
            self.assertEqual(send.call_args_list[0].args, send.call_args_list[1].args)
            self.assertEqual(json.loads(out.read_text())['support'], json.loads(original)['support'])
            self.assertEqual(lock.read_bytes(), original)
            verify.assert_called_once()

    def test_source_review_requires_new_evidence_and_keeps_both_answers(self):
        old = screen.encode(self.p, desk.screen_prompt(self.p), dict(formalisable=False, why='earlier opinion'))
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print'), \
                patch.object(screen.desk_peer, 'request_codebuddy', return_value=self.reply) as run, \
                patch.object(screen, 'check_statement', return_value='maxlean') as verify:
            first, text, quotes, lean, out = (Path(tmp) / n for n in ('first', 'text', 'quotes', 'lean', 'out'))
            first.write_text(json.dumps(old))
            text.write_bytes(b'Introduction\r\nA strict bound.\r\n')
            quotes.write_text('["A strict bound."]')
            lean.write_text('import Mathlib\ndef claim_1 : Prop := 1 < 2')
            args = ['5', '--out', str(out), '--previous', str(first), '--source-id', '2601.00005v1',
                    '--source', str(text), '--quotes', str(quotes), '--statement', str(lean)]
            self.assertEqual(screen.main(['check', *args]), 2)
            self.assertEqual(screen.main(['review', *args[:-2]]), 2)
            self.assertEqual(screen.main(['review', *args]), 0)
            self.assertEqual(screen.main(['check', *args]), 0)
            self.assertEqual(screen.main(['review', *args]), 0)
            verify.assert_called_once()
            run.assert_called_once()
            self.assertNotIn('earlier opinion', run.call_args.args[0])
            self.assertIn('A strict bound.', run.call_args.args[0])
            self.assertIn('def claim_1', run.call_args.args[0])
            self.assertEqual(json.loads(first.read_text()), old)
            self.assertNotIn('A strict bound.', out.read_text())
            self.assertNotIn('def claim_1', out.read_text())
            self.assertNotIn(tmp, out.read_text())
            row = json.loads(out.read_text())
            self.assertEqual(row['kind'], 'source_review')
            self.assertEqual(row['support']['spans'][0]['start_line'], 2)
            os.environ[screen.VARIABLE] = json.dumps([row])
            self.assertEqual(screen.ready([self.p], desk.screen_prompt), {5: self.reply})
            for bad in (dict(row, reply=dict(self.reply, why='changed')),
                        dict(row, support=dict(row['support'], source_id='2601.00004v1')),
                        dict(row, support=dict(row['support'], spans=[])),
                        dict(row, support=dict(row['support'], statement_sha256='f' * 64)),
                        dict(row, support=None), dict(row, kind='screen')):
                os.environ[screen.VARIABLE] = json.dumps([bad])
                self.assertFalse(screen.ready([self.p], desk.screen_prompt))
            os.environ[screen.VARIABLE] = json.dumps([old, row])
            self.assertFalse(screen.ready([self.p], desk.screen_prompt))
            text.write_text('Introduction\nA strict bound.\n')
            self.assertEqual(screen.main(['review', *args]), 2)
            args[2] = str(out.with_suffix('.other'))
            self.assertEqual(screen.main(['review', *args]), 2)
            run.assert_called_once()
            verify.assert_called_once()

    def test_source_input_rejects_hidden_theorem_in_tex(self):
        for source in (r'\begin{comment} Source theorem \end{comment}',
                       r'\end{document} Source theorem', r'\iffalse Source theorem \fi'):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, '正文'):
                screen.source_input(self.p, desk.screen_prompt(self.p), self.row, '2601.00005v2',
                                    source, ['Source theorem'], 'import Mathlib\ndef claim_1 : Prop := 1 < 2')

    def test_source_rejection_needs_an_explicit_paper_decision(self):
        prompt = desk.screen_prompt(self.p)
        _, support = screen.source_input(self.p, prompt, self.row, '2601.00005v2', 'Source theorem',
                                         ['Source theorem'], 'import Mathlib\ndef claim_1 : Prop := 1 < 2')
        no = dict(formalisable=False, why='Needs a large theory not present in Mathlib')

        def ready(reply):
            row = screen.encode(self.p, prompt, reply, support=support)
            os.environ[screen.VARIABLE] = json.dumps([row])
            return screen.ready(self.jobs, desk.screen_prompt)

        for reply in (no, dict(no, rejection_scope='candidate'), dict(no, rejection_scope='uncertain'),
                      dict(no, rejection_scope=['paper']), dict(no, rejection_scope='typo'),
                      dict(self.reply, rejection_scope='paper')):
            with self.subTest(reply=reply):
                self.assertFalse(ready(reply))
        paper = dict(no, rejection_scope='paper')
        self.assertEqual(ready(paper), {5: paper})
        self.assertEqual(ready(self.reply), {5: self.reply})
        os.environ[screen.VARIABLE] = json.dumps([screen.encode(self.p, prompt, no)])
        self.assertEqual(screen.ready(self.jobs, desk.screen_prompt), {5: no})

    def test_candidate_mismatch_keeps_receipt_and_never_rejects_the_paper(self):
        no = dict(formalisable=False, rejection_scope='candidate', why='Candidate dropped a hypothesis')
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print') as output, \
                patch.object(screen.desk_peer, 'request_codebuddy', return_value=no) as run, \
                patch.object(screen, 'check_statement', return_value='maxlean') as verify:
            first, text, quotes, lean, out = (Path(tmp) / n for n in ('first', 'text', 'quotes', 'lean', 'out'))
            first.write_text(json.dumps(self.row))
            text.write_text('A strict bound.')
            quotes.write_text('["A strict bound."]')
            lean.write_text('import Mathlib\ndef claim_1 : Prop := 1 ≤ 2')
            args = ['5', '--out', str(out), '--previous', str(first), '--source-id', '2601.00005v1',
                    '--source', str(text), '--quotes', str(quotes), '--statement', str(lean)]
            for action in ('review', 'check', 'review'):
                self.assertEqual(screen.main([action, *args]), 2)
                self.assertEqual(json.loads(output.call_args.args[0])['status'], 'needs_review')
            run.assert_called_once()
            verify.assert_called_once()
            self.assertIn('rejection_scope', run.call_args.args[0])
            self.assertEqual(json.loads(first.read_text()), self.row)
            row = json.loads(out.read_text())
            self.assertEqual(row['reply'], no)
            os.environ[screen.VARIABLE] = json.dumps([row])
            self.assertFalse(desk.sweep(None, lane='fast')['results'])
            row['reply']['rejection_scope'] = 'paper'
            os.environ[screen.VARIABLE] = json.dumps([row])
            self.assertFalse(screen.ready(self.jobs, desk.screen_prompt))

    def test_source_prompt_counts_lean_lines_independently_of_wrapping(self):
        prompt = desk.screen_prompt(self.p)
        for count, eol in ((2, '\n'), (29, '\r\n'), (30, '\n')):
            with self.subTest(count=count):
                code = eol.join(['import Mathlib'] + [''] * (count - 2) +
                                ['def claim_1 : Prop := ' + ' ' * 400 + '1 < 2']) + eol
                text, support = screen.source_input(
                    self.p, prompt, self.row, '2601.00005v2', 'Source theorem',
                    ['Source theorem'], code)
                header, body = text.rsplit('\n', 1)
                self.assertIn(f'候选文件实测 {count} 行', header)
                self.assertEqual(json.loads(body)['statement'], code)
                self.assertNotIn('line_count', support)

    def test_bad_source_never_reaches_model(self):
        prompt = desk.screen_prompt(self.p)
        code = 'import Mathlib\ndef claim_1 : Prop := 1 < 2'
        def make(row, raw, statement):
            return screen.source_input(self.p, prompt, row, '2601.00005v2', raw, ['Source theorem'], statement)

        _, support = make(self.row, 'Source theorem', code)
        second = screen.encode(self.p, prompt, self.reply, support=support)
        for row, raw, statement in ((second, 'Source theorem', code), (self.row, 'unrelated', code),
                                    (self.row, 'Source theorem and Source theorem', code),
                                    (self.row, 'Source theorem', 'import Mathlib'),
                                    (self.row, 'Source theorem', code + '\n#eval 2'),
                                    (self.row, 'Source theorem', code + '\n' * 32)):
            with self.assertRaises(ValueError):
                make(row, raw, statement)

    def test_statement_timeout_remains_a_stop_before_review(self):
        import maxlean_mcp
        with patch.object(maxlean_mcp, 'available', return_value=True), \
                patch.object(maxlean_mcp, 'default_client') as client, \
                patch.object(screen, '_sandbox_statement') as fallback:
            client().check.return_value = dict(status='timeout', error_count=0, sorry_count=0)
            with self.assertRaisesRegex(ValueError, 'MaxLean.*超时.*未请求初筛'):
                screen.check_statement('test', sandbox_on_transport_error=True)
            client().check.assert_called_once()
            fallback.assert_not_called()

    def test_statement_check_requires_clean_maxlean_reply(self):
        import maxlean_mcp
        good = dict(status='ok', error_count=0, sorry_count=0)
        with patch.object(maxlean_mcp, 'available', return_value=True), \
                patch.object(maxlean_mcp, 'default_client') as client:
            for reply in (None, {}, dict(good, status='failed'), dict(good, fault=True),
                          dict(good, error_count=1), dict(good, errors=['bad']), dict(good, sorry_count=1)):
                client().check.return_value = reply
                with self.assertRaises(ValueError):
                    screen.check_statement('test')
            client().check.return_value = good
            screen.check_statement('test')
            client().check.assert_called_with(code='test', strict_ci=True)

    def test_source_fallback_opt_in_and_one_request_after_verified_preview(self):
        import lean_check
        import maxlean_mcp
        statement = 'import Mathlib\ndef claim_1 : Prop := 1 < 2'
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print') as output, \
                patch.object(maxlean_mcp, 'available', return_value=True), \
                patch.object(maxlean_mcp, 'default_client') as client, \
                patch.object(lean_check, 'LEAN', Path(tmp)), \
                patch.object(lean_check, '_run_locked') as lean, \
                patch.object(screen.desk_peer, 'request_codebuddy', return_value=self.reply) as run:
            first, text, quotes, src, out = (Path(tmp) / n for n in ('first', 'text', 'quotes', 'lean', 'out'))
            lock = Path(tmp) / 'first.source-request'
            first.write_text(json.dumps(self.row))
            text.write_text('A strict bound.')
            quotes.write_text('["A strict bound."]')
            src.write_text(statement)
            args = ['review', '5', '--out', str(out), '--previous', str(first), '--source-id', '2601.00005v1',
                    '--source', str(text), '--quotes', str(quotes), '--statement', str(src)]
            client().check.side_effect = maxlean_mcp.MaxLeanTransportError('connection lost')
            self.assertEqual(screen.main(args), 2)
            args.append('--sandbox-on-transport-error')
            for prefix in ('', '   ', '""'):
                os.environ['LEAN_SANDBOX'] = prefix
                self.assertEqual(screen.main(args), 2)
            lean.assert_not_called()
            os.environ['LEAN_SANDBOX'] = 'isolated --offline'
            lean.return_value = (0, '', False)  # 只看退出码不够，必须取得公理清单。
            self.assertEqual(screen.main(args), 2)
            lean.return_value = (1, 'error: type mismatch', False)
            self.assertEqual(screen.main(args), 2)
            self.assertFalse(lock.exists() or out.exists())
            run.assert_not_called()

            def preview(prefix, cmd, seconds):
                self.assertEqual(prefix, ['isolated', '--offline'])
                self.assertEqual(cmd[:3], ['lake', 'env', 'lean'])
                path = Path(tmp) / cmd[3]
                self.assertEqual(path.parent, Path(tmp) / '.check')
                module = path.stem.replace('_', '.')
                self.assertIn(f'#print axioms {module}.claim_1', path.read_text())
                return 0, f"'{module}.claim_1' does not depend on any axioms", False

            lean.side_effect = preview
            self.assertEqual(screen.main(args), 0)
            self.assertEqual(json.loads(output.call_args.args[0])['statement_checker'], 'lean_sandbox')
            self.assertEqual(json.loads(lock.read_text())['statement_checker'], 'lean_sandbox')
            self.assertFalse(list((Path(tmp) / '.check').iterdir()))
            self.assertFalse((Path(tmp) / 'Audit').exists())
            calls = client().check.call_count
            self.assertEqual(screen.main(args), 0)
            self.assertEqual(client().check.call_count, calls)
            run.assert_called_once()
            self.assertEqual(json.loads(first.read_text()), self.row)

    def test_fallback_never_reinterprets_cloud_result_or_limit(self):
        import maxlean_mcp as mc
        with patch.object(mc, 'available', return_value=True) as enabled, \
                patch.object(mc, 'default_client') as client, patch.object(screen, '_sandbox_statement') as fallback:
            def check():
                return screen.check_statement('test', sandbox_on_transport_error=True)

            for exc in (mc.MaxLeanRateLimitError('429'), mc.MaxLeanAuthError('401'),
                        mc.MaxLeanError('invalid'), mc.MaxLeanError('deadline', skip='deadline')):
                client().check.side_effect = exc
                with self.assertRaises(mc.MaxLeanError):
                    check()
            client().check.side_effect = None
            good = dict(status='ok', error_count=0, sorry_count=0)
            for reply in (None, {}, dict(good, fault=True), dict(good, errors=['bad']), dict(good, sorry_count=1)):
                client().check.return_value = reply
                with self.assertRaises(ValueError):
                    check()
            client().check.return_value = good
            self.assertEqual(check(), 'maxlean')
            enabled.return_value = False
            with self.assertRaises(ValueError):
                check()
            fallback.assert_not_called()

    def test_reschedule_requires_an_unchanged_outage_record_and_reply(self):
        before = dict(self.p, tries=0, outages=4, error='HTTP 429', retry_at='2026-12-20T01:00:00Z')
        later = dict(before, outages=5, error='平台暂时不可用', retry_at='2026-12-20T02:00:00Z')
        saved = screen.encode(before, desk.screen_prompt(before), self.reply)
        row = screen.revalidate(before, later, saved, desk.screen_prompt)
        self.assertNotEqual(row['key'], saved['key'])
        self.assertEqual(row['reply'], saved['reply'])
        with patch.dict(os.environ, {screen.VARIABLE: json.dumps([row])}):
            self.assertEqual(screen.ready([later], desk.screen_prompt), {5: self.reply})
            self.assertFalse(screen.ready([before], desk.screen_prompt))
            self.assertFalse(screen.ready([dict(later, title='changed')], desk.screen_prompt))
        for change in (dict(issue=2), dict(status='accepted'), dict(abstract='different'), dict(note='changed'),
                       dict(at='new'), dict(user='new'), dict(tries=1), dict(outages=3), dict(outages=True),
                       dict(error='模型回复无法解析'), dict(retry_at=before['retry_at']), dict(retry_at='not a date')):
            with self.subTest(change=change), self.assertRaises(ValueError):
                screen.revalidate(before, dict(later, **change), saved, desk.screen_prompt)
        for bad in (dict(saved, key='bad'), dict(saved, provider='unknown'), dict(saved, model='other')):
            with self.assertRaises(ValueError):
                screen.revalidate(before, later, bad, desk.screen_prompt)
        with self.assertRaises(ValueError):
            screen.revalidate(before, later, saved, lambda p: 'changed')
        with self.assertRaises(ValueError):
            screen.at_commit('--help', 5)

    def test_prepare_does_not_advance_online_queue_or_recall_model(self):
        first = dict(self.p, tries=0, outages=4, error='HTTP 402', retry_at='2031-01-01T00:00:00Z')
        current = dict(first, outages=5, retry_at='2031-01-01T01:00:00Z')
        with tempfile.TemporaryDirectory() as tmp, patch('builtins.print') as log, \
                patch.object(desk, 'screens', return_value=[]), \
                patch.object(desk.ci, 'load', side_effect=lambda name, default=None:
                             [current] if name == 'proposals.json' else default), \
                patch.object(screen, 'at_commit', return_value=first), \
                patch.object(screen.desk_peer, 'request_codebuddy') as api:
            before = Path(tmp) / 'old.json'
            out = Path(tmp) / 'prepared.json'
            original = screen.encode(first, desk.screen_prompt(first), self.reply)
            before.write_text(json.dumps(original))
            args = ['5', '--out', str(out)]
            self.assertEqual(screen.main(['review', *args]), 2)
            self.assertEqual(screen.main(['recheck', *args, '--prepare', '--previous', str(before),
                                          '--at', 'a' * 40]), 0)
            self.assertEqual(json.loads(log.call_args.args[0])['status'], 'prepared')
            self.assertEqual(json.loads(before.read_text()), original)
            self.assertEqual(screen.main(['check', *args, '--prepare']), 0)
            os.environ[screen.VARIABLE] = json.dumps([json.loads(out.read_text())])
            self.assertFalse(desk.sweep(None, lane='fast')['results'])
            api.assert_not_called()
