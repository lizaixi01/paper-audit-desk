"""只用临时文件，测试本机双稿复核从取件到主线写回的约束。"""
import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ai_desk as ai
import desk_pair as pair
import desk_peer
import lean_check
import lean_desk as ld
import pair_receipt


class LocalPair(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = r'\section{Statement} All natural numbers are nonnegative.'
        self.duties = {}
        for p in (patch.object(ld, 'load_duties', return_value=self.duties),
                  patch.object(lean_check, 'module_path', lambda name: self.root / name),
                  patch.object(ai, '_past_deadline', return_value=False),
                  patch.object(ai, 'paper_source', side_effect=lambda *a: self.source),
                  patch.object(ai, '_mcp_review_lint_section', return_value='DYNAMIC LINT'),
                  patch.object(ai, 'review_llm', side_effect=AssertionError('unexpected online model')),
                  patch.dict(os.environ, {pair.VARIABLE: '', 'DESK_AI_REVIEW_CHUNK': '4'})):
            p.start()
            self.addCleanup(p.stop)
        self.s = dict(forms={}, claims={})
        for i, fid in enumerate(('A20', 'A20s1')):
            f = self.s['forms'][fid] = dict(
                id=fid, paper='2501.00001', version='v2', user=('first', 'second')[i],
                issue=20+i, at=f'2026-02-0{i+1}T00:00:00Z', agent=dict(model='gpt-6', harness='cli'))
            if i:
                f['second_of'] = 'A20.claim_1'
            else:
                f['review_first'] = True
            cid = fid + '.claim_1'
            self.s['claims'][cid] = dict(
                id=cid, form=fid, paper=f['paper'], label='Lemma 1', user=f['user'], original='p. 1',
                status=('pending', 'second')[i], plain=('作者对自然数非负的说明', '')[i],
                reports=[], reviews=[], equiv=[])
            (self.root / ('Audit.' + fid)).write_text(
                f'namespace Audit.{fid}\ndef claim_1 : Prop := ∀ n : ℕ, 0 ≤ n\nend Audit.{fid}\n')
        self.c = self.s['claims']['A20.claim_1']
        self.other = self.s['forms']['A20s1']
        self.reply = dict(claims={
            k: dict(checklist=dict.fromkeys(ld.CHECKLIST, True), verdict='ok',
                    readback='对任意自然数，零都不大于这个数。', note='第 1 页，Lemma 1。')
            for k in ('claim_1', 'peer_claim_1')}, coverage=dict(results=['not trusted']))

    def stage(self):
        req, prompt = pair.prepare(self.s, 'A20')
        self.assertIn(self.source, prompt)
        self.assertNotIn('DYNAMIC LINT', prompt)
        self.assertIn('peer_claim_1', prompt)
        row = pair_receipt.encode(req, self.reply)
        os.environ[pair.VARIABLE] = json.dumps([row])
        return ai.review('A20', None, s=self.s)

    def equivalent(self):
        self.c['equiv'].append(dict(other='A20s1.claim_1', user='second'))

    def test_normal_gate_cache_and_provenance(self):
        v = self.stage()
        self.assertFalse(ld.stale_peer_reply(self.s, v))
        self.assertNotIn('coverage', v)
        ld.apply_ai(self.s, v, write=False)
        self.assertEqual(self.c['status'], 'pending')
        self.assertFalse(self.c['reviews'])
        self.assertEqual(self.c['ai_pair']['held'], v['reviews']['claim_1'])
        self.assertTrue(ld.stale_peer_reply(self.s, v))
        self.equivalent()
        os.environ[pair.VARIABLE] = ''
        held = ai.review('A20', None, s=self.s)
        ld.apply_ai(self.s, held)
        self.assertEqual(self.c['status'], 'frozen')
        entry, = self.c['reviews']
        self.assertEqual(entry['pair']['issue'], 21)
        self.assertEqual(entry['local_review']['model'], desk_peer.MODEL)
        self.assertNotIn('primary', entry['local_review'])
        ld.apply_ai(self.s, held)
        self.assertEqual(len(self.c['reviews']), 1)

    def test_problem_in_second_must_block(self):
        self.equivalent()
        self.reply['claims']['peer_claim_1'].update(verdict='problem', note='第二版漏掉了假设。')
        v = self.stage()
        self.assertEqual(v['reviews']['claim_1']['verdict'], 'problem')
        ld.apply_ai(self.s, v)
        self.assertEqual(self.c['status'], 'disputed')
        entry, = self.c['reviews']
        self.assertEqual(entry['local_review']['primary'], dict(verdict='ok', note='第 1 页，Lemma 1。'))
        self.assertEqual(entry['pair']['note'], '第二版漏掉了假设。')
        self.assertIn('第二版漏掉了假设。', entry['note'])

    def test_unavailable_reviewers_skip_download_but_accept_local_pair(self):
        with patch.object(ai, 'configured', side_effect=lambda p: p in ('strong', 'peer')), \
                patch.object(ai, 'DEAD', {'strong', 'peer'}), patch.dict(ai.CALLS, clear=True):
            with self.assertRaisesRegex(RuntimeError, '没有可用的模型渠道'):
                ai.review('A20', None, s=self.s)
            ai.paper_source.assert_not_called()
            ai._mcp_review_lint_section.assert_not_called()
            self.assertEqual(ai.CALLS['review_deferred'], 1)
            v = self.stage()
            self.assertEqual(v['reviews']['claim_1']['verdict'], 'ok')
            self.assertFalse(ld.stale_peer_reply(self.s, v))

    def test_no_unused_lint_after_billing_failures(self):
        with patch.object(ai, 'configured', side_effect=lambda p: p in ('strong', 'peer', 'pirten')), \
                patch.object(ai.pirten, 'permitted', return_value=False), \
                patch.object(ai, 'DEAD', {'strong', 'peer'}), \
                patch.object(ai, 'review_llm', side_effect=RuntimeError('没有可用的模型渠道')) as review:
            with self.assertRaisesRegex(RuntimeError, '没有可用的模型渠道'):
                ai.review('A20', None, s=self.s)
            ai._mcp_review_lint_section.assert_not_called()
            self.assertIn(self.source, review.call_args.args[0])
            self.assertNotIn('DYNAMIC LINT', review.call_args.args[0])
            ai.DEAD.remove('peer')
            with patch.dict(ai.COOLDOWN, {'peer': 1e12}):
                with self.assertRaisesRegex(RuntimeError, '没有可用的模型渠道'):
                    ai.review('A20', None, s=self.s)
            ai._mcp_review_lint_section.assert_called_once()
            self.assertIn('DYNAMIC LINT', review.call_args.args[0])

    def test_review_lint_only_for_matching_candidates_or_explicit_callback(self):
        with patch.object(ai, 'configured', side_effect=lambda p: p == 'step'), patch.object(ai, 'DEAD', set()):
            self.assertFalse(ai._review_can_use_lint(['free', 'peer']))
            self.assertTrue(ai._review_can_use_lint(['step']))
        with patch.object(ai, 'configured', return_value=False):
            self.assertFalse(ai._review_can_use_lint(ai.JUDGE_PROVIDERS + ai.FREE_PROVIDERS))
            prompts = []
            ai.review('A20', None, s=self.s, ask=lambda p: prompts.append(p) or json.dumps(self.reply))
            self.assertIn('DYNAMIC LINT', prompts[0])

    def test_late_changes_do_not_use_a_try_or_store_a_vote(self):
        self.equivalent()
        v = self.stage()
        for obj, field, val in (
                (self.other, 'version', 'v1'), (self.other, 'issue', 200),
                (self.other, 'at', 'tomorrow'), (self.other, 'user', 'other user'),
                (self.other, 'agent', dict(model='deepseek-v4', harness='cli')),
                (self.s['forms']['A20'], 'skipped', [dict(label='Lemma 4', why='other')]),
                (self.c, 'plain', '有变化'), (self.c, 'ai_first', {'held': 'one'}),
                (self.duties, self.c['id'], True), (os.environ, pair.VARIABLE, '[]'),
                (self.c, 'attached', {'kind': 'refute'}),
                (v['reviews']['claim_1'], 'verdict', 'problem'),
                (v['reviews']['claim_1']['pair'], 'readback', 'changed'),
                (v, 'coverage', {'results': ['not allowed']})):
            with self.subTest(field=field), patch.dict(obj, {field: val}):
                self.assertTrue(ld.stale_peer_reply(self.s, v))
                ld.apply_ai(self.s, v)
                self.assertEqual(self.c['status'], 'pending')
                self.assertNotIn('ai_review', self.s['forms']['A20'])
        p = self.root / 'Audit.A20s1'
        p.write_text(p.read_text() + '-- changed\n')
        self.assertTrue(ld.stale_peer_reply(self.s, v))
        self.assertIsNone(pair.lookup(self.s, 'A20'))

    def test_cancelled_or_altered_receipt_cannot_impersonate_cache(self):
        self.equivalent()
        v = self.stage()
        del v['pair_receipt']
        ld.apply_ai(self.s, v)
        self.assertEqual(self.c['status'], 'pending')
        self.assertNotIn('ai_review', self.s['forms']['A20'])

    def test_no_cached_vote_after_source_identity_changes(self):
        ld.apply_ai(self.s, self.stage())
        self.other['agent']['model'] = 'deepseek-v4'
        self.equivalent()
        self.assertIsNone(ld.cached_pair(self.s, self.c))

    def test_no_incomplete_expired_or_untrusted_data(self):
        self.stage()
        raw = os.environ[pair.VARIABLE]
        for text in ('bad', raw.replace('[', '[null,', 1), json.dumps(json.loads(raw) * 2)):
            with patch.dict(os.environ, {pair.VARIABLE: text}):
                self.assertIsNone(pair.lookup(self.s, 'A20'))
        for field, value in (('model', 'unknown'), ('harness', 'CodeBuddy'), ('model', 'deepseek-v4')):
            with patch.dict(self.other['agent'], {field: value}):
                with self.assertRaises(ValueError):
                    pair.scope(self.s, 'A20')
        with patch.object(lean_check, 'attached', return_value=[('refute', 'claim_1')]):
            self.assertIsNone(pair.lookup(self.s, 'A20'))
        with patch.object(ai, '_compact_lean_for_prompt', return_value='123 chars omitted for prompt length'):
            with self.assertRaises(ValueError):
                pair.prepare(self.s, 'A20')
        self.source += ' changed'
        self.assertIsNone(pair.lookup(self.s, 'A20'))
        self.source = 'x' * ai.SOURCE_LIMIT
        with self.assertRaises(ValueError):
            pair.prepare(self.s, 'A20')

    def test_explicit_model_stays_independent(self):
        self.stage()
        with patch.object(ai, 'ask_json_meta', return_value=(self.reply, {})) as call:
            v = ai.review('A20', None, ask=lambda x: None, s=self.s)
        self.assertNotIn('pair_receipt', v)
        self.assertIn('DYNAMIC LINT', call.call_args.args[1])

    def test_cli_review_check_no_resampling(self):
        dest = self.root / 'review.json'
        text = json.dumps(self.reply)
        with patch.object(ld, 'state', return_value=self.s), contextlib.redirect_stdout(io.StringIO()), \
                patch.object(desk_peer, 'request_codebuddy', return_value=text) as request:
            for action in ('review', 'review', 'check'):
                self.assertEqual(pair.main([action, 'A20', '--out', str(dest)]), 0)
            before = dest.read_bytes()
            self.source += ' changed'
            self.assertEqual(pair.main(['review', 'A20', '--out', str(dest)]), 1)
            self.assertEqual(dest.read_bytes(), before)
            request.assert_called_once()
            self.assertTrue(request.call_args.kwargs['raw'])
        for invalid in ('{"a":1,"a":2}', '{"ok":NaN}', '{"a": 1}{}', '[]'):
            with self.assertRaises(ValueError):
                pair_receipt.parse(invalid)
