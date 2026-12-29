"""独立复核只补缺失的票，不能由投稿内容或重复渠道产生。"""
import json
import os
import unittest
from unittest.mock import Mock, patch

import ai_desk as desk
import desk_draft
import desk_equiv
import desk_peer as peer
import judge_votes
import lean_desk


class PeerReviews(unittest.TestCase):
    def setUp(self):
        self.cid = 'A123.claim_1'
        self.c = dict(id=self.cid, paper='1234.56789', form='A123', label='T1', status='refuted',
                      result=dict(module='Sub.Example', name='answer', issue=99))
        self.s = dict(forms={'A123': dict(version='v1')}, claims={self.cid: self.c})
        self.first = dict(provider='pirten', model='gpt-6.3-astra', reason='independent', severity='实质性')
        self.reply = dict(equivalent=False, matches_paper='first', difference='bound', why='line 10')
        self.prompt = 'Check the statements against the paper'
        self.source = 'Paper'
        self.request = ('differ', self.cid, 'v1', self.source, self.prompt, 'key', [self.first])
        for ctx in (patch.dict(os.environ, {peer.VARIABLE: ''}),
                    patch.dict(desk._PAPER_CACHE, {(self.c['paper'], 'v1'): self.source}),
                    patch.dict(desk.CALLS, clear=True)):
            ctx.start()
            self.addCleanup(ctx.stop)

    def test_exact_prompt_source_claim_epoch_and_votes(self):
        row = peer.encode(self.request, self.reply)
        os.environ[peer.VARIABLE] = json.dumps([row])
        reply, meta = peer.lookup(*self.request)
        self.assertEqual(reply, self.reply)
        self.assertEqual(meta, dict(provider='codebuddy', model='deepseek-v4.1-flash'))
        for i, value in enumerate(['judge', 'A123.claim_2', 'v2', 'updated', 'reworded', 'new report',
                                   [dict(self.first, reason='new vote')]]):
            args = list(self.request)
            args[i] = value
            self.assertIsNone(peer.lookup(*args))
        for value in ('{', '{}', '[null]', json.dumps([row, row]), json.dumps([dict(row, model='other')]),
                      json.dumps([dict(row, reply={})]), json.dumps([dict(row, provider='pirten')])):
            os.environ[peer.VARIABLE] = value
            self.assertIsNone(peer.lookup(*self.request))

    def test_reject_same_family_or_route_despite_matching_fingerprint(self):
        for votes in ([], [{}], [dict(provider='CodeBuddy', model='other')],
                      [dict(provider='free', model='vendor/DeepSeek-v4.1:free')],
                      [self.first, dict(provider='direct', model='deepseek-v4')]):
            request = (*self.request[:-1], votes)
            os.environ[peer.VARIABLE] = json.dumps([peer.encode(request, self.reply)])
            self.assertIsNone(peer.lookup(*request))
        for reply in ({'severity': 'bogus', 'reason': 'x'}, {'severity': 'minor', 'reason': ''}):
            self.assertFalse(peer.valid_reply('judge', self.cid, reply))

    def test_billing_pause_precedes_paper_download_and_preserves_retries(self):
        # 写证明的备用模型仍可用，但不能给审核投票。
        self.s['forms']['A123'].update(id='A123', paper=self.c['paper'], user='first')
        with patch.object(desk, 'configured', side_effect=lambda p: p in ('peer', 'strong', 'backup')), \
                patch.object(desk, 'DEAD', {'peer', 'strong'}), \
                patch.object(desk, 'differ_prompt', return_value=(self.prompt, 'lean', self.source)) as prompt, \
                patch.object(desk, 'paper_source', return_value=self.source) as paper, \
                patch.object(desk, '_lean_statements', return_value='lean') as lean, \
                patch.object(desk, 'llm', side_effect=RuntimeError('没有可用的模型渠道')) as llm:
            self.assertFalse(desk._writers_paused())
            for fn, key in ((desk.cover, 'A123'), (desk.main_theorem, 'A123'), (desk.differ, self.cid)):
                with self.subTest(fn=fn.__name__):
                    with self.assertRaisesRegex(RuntimeError, '没有可用的模型渠道') as exc:
                        fn(self.s, key)
                    self.assertTrue(lean_desk.transient(exc.exception))
            for spy in (prompt, paper, lean, llm):
                spy.assert_not_called()
            self.assertEqual(desk.CALLS, dict(cover_deferred=1, main_deferred=1, differ_deferred=1))

    def test_reader_cooldown_recovery_and_custom_reader_still_get_the_source(self):
        self.s['forms']['A123'].update(paper=self.c['paper'], coverage=dict(results=['T1']))
        with patch.object(desk, 'configured', side_effect=lambda p: p == 'peer'), \
                patch.object(desk, 'DEAD', {'peer'}), patch.object(desk, 'COOLDOWN', {'peer': 1e12}), \
                patch.object(desk, 'paper_source', return_value=self.source) as paper, \
                patch.object(desk, 'llm', return_value='{"main":"T1"}') as llm:
            cb = Mock(return_value='{"main":"T1"}')
            self.assertEqual(desk.main_theorem(self.s, 'A123', ask=cb)['main'], 'T1')
            llm.assert_not_called()
            desk.DEAD.remove('peer')
            self.assertEqual(desk.main_theorem(self.s, 'A123')['main'], 'T1')
            llm.assert_called_once()
            self.assertEqual(paper.call_count, 2)

    def test_differ_no_resampling_and_late_result_rejected(self):
        key = lean_desk.review_key(self.s, self.c, 'differ')
        self.c['ai_differ'] = dict(held=dict(key=lean_desk.digest(key, self.prompt), vote=self.first))
        with patch.object(desk, 'differ_prompt', return_value=(self.prompt, 'lean', self.source)), \
                patch.object(desk, 'configured', side_effect=lambda p: p == 'peer'), \
                patch.object(desk, 'DEAD', {'peer'}), \
                patch.object(desk, 'second_opinion', side_effect=AssertionError('must use matching vote')), \
                patch.object(desk, 'llm', side_effect=AssertionError('no first vote redraw')), \
                patch.object(desk, 'llm_equiv', return_value=False):
            request = desk.peer_request(self.s, self.cid, 'differ')
            os.environ[peer.VARIABLE] = json.dumps([peer.encode(request, self.reply)])
            result = desk.differ(self.s, self.cid)
        self.assertEqual([v['provider'] for v in result['verdicts']], ['pirten', 'codebuddy'])
        self.assertEqual(desk.CALLS['codebuddy_peer'], 1)
        self.c['ai_differ']['held']['vote'] = dict(self.first, reason='replaced')
        with patch.object(lean_desk, 'apply_differ') as write:
            lean_desk.apply_ai(self.s, result)
            write.assert_not_called()

    def test_judge_resume_second_and_tiebreak_without_reusing_first(self):
        other = dict(provider='other', model='qwen3', severity='轻微', reason='B')
        for votes in ([self.first], [self.first, other]):
            self.c['judge_held'] = dict(key=desk._held_key(self.c), votes=votes)
            args = dict(pid=self.c['paper'], version='v1', label='T1', lean='L', proof='P',
                        paper='Original', main='M')
            with patch.object(desk, 'judge_args', return_value=args), \
                    patch.object(desk, 'second_opinion', side_effect=AssertionError('unexpected live vote')):
                req = desk.peer_request(self.s, self.cid, 'judge')
                value = 'minor' if len(votes) == 2 else 'substantive'
                row = peer.encode(req, dict(severity=value, reason='source argument'))
                os.environ[peer.VARIABLE] = json.dumps([row])
                # 判完以后模拟最新版本核对暂时离线，必须保存有效票。
                result = desk.judge(self.s, self.cid, latest=Mock(side_effect=RuntimeError('timeout')))
            self.assertEqual(result['error'], 'timeout')
            saved = result['held']['votes']
            self.assertEqual(saved[:-1], votes)
            self.assertEqual(saved[-1]['provider'], peer.PROVIDER)
            self.assertEqual(judge_votes.prefix(saved), saved)
            self.assertIn('peer_input_key', result)

    def test_misformal_report_requires_active_first_vote(self):
        self.c['reports'] = [dict(status='open', issue=2)]
        key = lean_desk.review_key(self.s, self.c, 'misformal')
        self.c['ai_misformal'] = dict(held=dict(key=lean_desk.digest(key, self.prompt), vote=self.first))
        with patch.object(lean_desk, 'confirmed', return_value=True), patch.object(desk, 'review_prompt', return_value=self.prompt):
            key = lean_desk.review_key(self.s, self.c, 'misformal')
            self.c['ai_misformal']['held']['key'] = lean_desk.digest(key, self.prompt)
            req = desk.peer_request(self.s, self.cid, 'misformal')
            row = peer.encode(req, dict(claims=dict(claim_1=dict(verdict='problem', note='source'))))
            os.environ[peer.VARIABLE] = json.dumps([row])
            result = desk.misformal(self.s, self.cid)
            self.assertEqual(result['reviews'][-1]['provider'], peer.PROVIDER)
            self.c['reports'][0]['issue'] += 1
            with self.assertRaises(ValueError):
                desk.peer_request(self.s, self.cid, 'misformal')

    def test_cli_accepts_only_a_single_session_with_attributed_output(self):
        ev = [dict(type='system', model=peer.MODEL, session_id='first'),
              dict(type='assistant', message=dict(model=peer.MODEL, content=[]), session_id='first'),
              dict(type='result', subtype='success', result=json.dumps(self.reply), num_turns=3, session_id='first')]
        def read(events):
            return peer.parse_events('\n'.join(map(json.dumps, events)))
        self.assertEqual(read(ev), self.reply)
        self.assertEqual(peer.parse_events('\n'.join(map(json.dumps, ev)), raw=True), json.dumps(self.reply))
        for bad in ([ev[0], ev[2]], ev + [ev[-1]], ev + [dict(type='user')], ev + [dict(type='result', is_error=True)],
                    ev + [dict(type='assistant', message=dict(model='other'))],
                    ev + [dict(type='assistant', message=dict(content=[dict(type='tool_use')]))],
                    ev + [dict(type='stream_event', event=dict(content_block=dict(type='tool_use')))],
                    ev + [dict(session_id='second')]):
            with self.assertRaises(ValueError):
                read(bad)
            with self.assertRaises(ValueError):
                peer.parse_events('\n'.join(map(json.dumps, bad)), raw=True)
        with patch.dict(os.environ, dict(PIRTEN_API_KEY='secret', GH_TOKEN='secret')), \
                patch.object(peer.subprocess, 'run', return_value=Mock(stdout='\n'.join(map(json.dumps, ev)))) as run:
            self.assertEqual(peer.request_codebuddy('private input'), self.reply)
        args = run.call_args.args[0]
        self.assertEqual(args[args.index('--tools') + 1], '')
        self.assertIn('--strict-mcp-config', args)
        self.assertNotIn('private input', args)
        self.assertNotIn('secret', run.call_args.kwargs['env'].values())

    def test_local_drafts_split_only_selected_jobs_and_leave_the_rest_batched(self):
        items = [dict(self.c, id=f'A123.claim_{k}') for k in range(1, 5)]
        ids = [c['id'] for c in items]
        staged = [dict(claim=cid) for cid in (ids[1], ids[3])]
        jobs = []

        def run(s, cid, *args):
            jobs.append(cid)
            return dict(kind='second', claim=cid, error='timeout')

        def many(s, group, *args):
            jobs.append(group)
            return [dict(kind='second', claim=cid, error='timeout') for cid in group]

        with patch.dict(os.environ, {desk_draft.VARIABLE: json.dumps(staged), 'DESK_AI_SECOND_BATCH': '4'}), \
                patch.object(lean_desk, 'state', return_value=self.s), \
                patch.object(desk, 'todo', return_value=([], items, [], [], [], [])), \
                patch.object(lean_desk, 'apply_ai'), patch.object(desk, 'main_todo', return_value=[]), \
                patch.object(desk, 'usage'), patch.object(desk, 'second', side_effect=run), \
                patch.object(desk, 'second_batch', side_effect=many):
            desk.sweep(None, lane='slow', fetch=Mock(), check_sol=Mock(), workers=1, limits=dict(second=3))
        self.assertEqual(jobs, [ids[1], [ids[0], ids[2]]])

    def test_equiv_candidates_only_split_existing_jobs_within_the_limit(self):
        items = [dict(self.c, id=f'A123.claim_{i}') for i in range(1, 5)]
        ids = [c['id'] for c in items]
        for cid in ids:
            self.s['forms'][lean_desk.second_id(cid)] = dict(second_of=cid)
        staged = [dict(claim=cid) for cid in (ids[1], ids[3])]
        jobs = []

        def run(s, cid, *args):
            jobs.append(cid)
            return dict(kind='second', claim=cid, error='timeout')

        def many(s, group, *args):
            jobs.append(group)
            return [dict(kind='second', claim=cid, error='timeout') for cid in group]

        with patch.dict(os.environ, {desk_equiv.VARIABLE: json.dumps(staged), 'DESK_AI_SECOND_BATCH': '4'}), \
                patch.object(lean_desk, 'state', return_value=self.s), \
                patch.object(desk, 'todo', return_value=([], items, [], [], [], [])), \
                patch.object(lean_desk, 'apply_ai'), patch.object(desk, 'main_todo', return_value=[]), \
                patch.object(desk, 'usage'), patch.object(desk, 'second', side_effect=run), \
                patch.object(desk, 'equiv_batch', side_effect=many):
            desk.sweep(None, lane='slow', fetch=Mock(), limits=dict(second=3))
        self.assertEqual(jobs, [ids[1], [ids[0], ids[2]]])

    def test_cached_differ_runs_before_generation_once_with_same_quota(self):
        c = self.c
        c['ai_differ'] = dict(held=dict(vote=self.first))
        slow = dict(id='A123.claim_2', form='A123', paper=c['paper'], status='proved')
        extra = dict(id='A123.claim_3', form='A123', paper=c['paper'], status='proved')
        queue = ([], [slow], [], [], [], [c, extra])
        jobs = []
        def run(kind, cid):
            jobs.append((kind, cid))
            return dict(kind=kind, claim=cid, error='timeout')
        os.environ[peer.VARIABLE] = json.dumps([peer.encode(self.request, self.reply)])
        with patch.object(lean_desk, 'state', return_value=self.s), patch.object(desk, 'todo', return_value=queue), \
                patch.object(lean_desk, 'apply_ai'), patch.object(desk, 'main_todo', return_value=[]), \
                patch.object(lean_desk, 'unvetted_equivs', return_value=[]), patch.object(desk, 'usage'), \
                patch.object(desk, 'second', side_effect=lambda s, cid, *args: run('second', cid)), \
                patch.object(desk, 'differ', side_effect=lambda s, cid, *args: run('differ', cid)):
            desk.sweep(None, lane='slow', fetch=Mock(), check=Mock(), workers=1, limits=dict(differ=1))
        self.assertEqual(jobs, [('differ', self.cid), ('second', slow['id'])])
