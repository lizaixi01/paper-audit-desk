"""人工核实的旧 AI 串稿只允许原子替换，不能变成发票或改分的入口。"""
import contextlib
import copy
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ai_desk as ai
import desk_crossed as repair
import desk_draft
import lean_check as lc
import lean_desk as desk


class ReplaceCopiedDraft(unittest.TestCase):
    source = 'import Mathlib\ndef claim_1 : Prop := ∀ n : ℕ, n ≤ n + 1\n'
    paper = 'Example 2.7. For all natural numbers, n is bounded by n+1. An equality criterion follows.'

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cid, self.other = 'A10.claim_1', 'A10.claim_2'
        self.current = self.root / 'Audit.A10s1'
        self.limits = 'legacy=0,legacy_claims=' + self.cid
        for p in (patch.object(lc, 'module_path', lambda name: self.root / name),
                  patch.object(desk, 'load_duties', return_value={}),
                  patch.object(ai, 'paper_source', return_value=self.paper),
                  patch.object(ai, '_run_equiv', side_effect=AssertionError('禁止复用旧证明')),
                  patch.object(ai, 'llm', side_effect=AssertionError('禁止临时重抽')),
                  patch.dict(os.environ, {'DESK_AI_LIMITS': self.limits, desk_draft.VARIABLE: '[]'})):
            p.start()
            self.addCleanup(p.stop)
        original = dict(id='A10', user='author', issue=10, at='2026-12-01T10:15:00Z',
                        package=True, version='v1', paper='2501.12345')
        self.s = {'forms': {'A10': original}, 'claims': {}}
        lc.module_path('Audit.A10').write_text(
            'def claim_1 : Prop := ∀ a : ℕ, a ≤ a+1\ndef claim_2 : Prop := ∀ a : ℕ, a ≠ a+1\n')
        for num, part in ((1, 'upper bound'), (2, 'equality case')):
            cid = 'A10.claim_' + str(num)
            sid = desk.second_id(cid)
            bid = sid + '.claim_1'
            label = 'Theorem 2.7 (' + part + ')'
            c = dict(id=cid, form='A10', paper=original['paper'], status='proved', user='author',
                     result=dict(at='2026-12-02T12:00:00Z', issue=10), original=part, label=label,
                     equiv=[], reports=[], reviews=[], ai_equiv=dict(tries=1))
            self.s['claims'][cid] = c
            self.s['forms'][sid] = dict(id=sid, paper=c['paper'], user=desk.AI_USER, issue=10, version='v1',
                                        at=f'2026-12-0{6-num}T12:00:00Z', second_of=cid)
            self.s['claims'][bid] = dict(id=bid, form=sid, paper=c['paper'], user=desk.AI_USER, status='second',
                                         original='equality case', label=label, equiv=[], reports=[], reviews=[])
            if num == 2:
                c['equiv'] = [dict(other=bid, user='reviewer', nv=True)]
            name = 'Audit.' + sid
            lc.module_path(name).write_text(lc.wrap(name, ['Mathlib'], 'def claim_1 : Prop := ∀ k : ℕ, k ≠ k+1'))
        self.c = self.s['claims'][self.cid]
        self.twin = self.s['claims'][self.other]
        self.b = self.s['claims']['A10s1.claim_1']
        self.f = self.s['forms']['A10s1']
        self.old = self.current.read_bytes()
        fence = chr(96) * 3
        self.text = (f'{fence}lean\n{self.source}{fence}\n{fence}json\n'
                     '{"original": "For all natural numbers, n is bounded by n+1."}\n' + fence)
        self.row = repair.encode(self.s, self.cid, self.other, self.paper, self.text)
        self.configure([self.row])

    def configure(self, rows):
        os.environ[desk_draft.VARIABLE] = json.dumps(rows)

    def checked(self):
        with patch.object(lc, 'check_formalisation', return_value=dict(ok=True)) as run:
            result = ai.second(self.s, self.cid)
        run.assert_called_once_with('10s1', ai.lean_block(self.text), ['claim_1'], preview=True)
        self.assertTrue(result['ok'])
        self.assertEqual(result['repair'], repair.digest(self.row))
        self.assertNotIn('source', result)
        return result

    def test_apply_only_at_record_time_without_score_or_second_attempt(self):
        before = copy.deepcopy(self.s)
        result = self.checked()
        desk.apply_ai(self.s, result, write=False)
        self.assertEqual(self.s, before)
        self.assertEqual(self.current.read_bytes(), self.old)
        desk.apply_ai(self.s, result, write=True)
        self.assertNotEqual(self.current.read_bytes(), self.old)
        self.assertIn('n ≤ n + 1', self.current.read_text())
        self.assertEqual(self.c['status'], 'proved')
        self.assertEqual(self.c['result'], before['claims'][self.cid]['result'])
        self.assertEqual(self.twin, before['claims'][self.other])
        self.assertEqual(desk.second_redos(self.c), 0)
        self.assertFalse(self.c['equiv'])
        self.assertFalse(desk.second_done(self.s, self.c))
        self.assertNotIn('ai_equiv', self.c)
        self.assertEqual(self.c['second_corrected']['twin'], self.other)
        self.assertIn('natural numbers', self.b['original'])
        self.assertFalse(repair.apply(self.s, result))

    def test_source_or_approval_changed_between_stages(self):
        result = self.checked()
        for rows in ([], [self.row, self.row], [dict(self.row, text=self.text + ' ')], [dict(self.row, model='different')]):
            with self.subTest(rows=len(rows)):
                self.configure(rows)
                self.assertFalse(repair.apply(self.s, result))
        self.configure([self.row])
        for target, attr in [(self.c, dict(original='new')), (self.c, dict(status='retired')),
                             (self.c, dict(reports=[{'status': 'open'}])), (self.b, dict(equiv=[{}])),
                             (self.c, dict(ai_differ={'held': {'vote': 'pending'}})),
                             (self.f, dict(version='v2')), (self.f, dict(user='human')),
                             (self.b, dict(user='human')), (self.f, dict(second_of=self.other)),
                             (self.twin, dict(equiv=[])), (self.twin, dict(status='retired')),
                             (self.twin, dict(equiv=[dict(other='A10s2.claim_1', nv=False)]))]:
            with self.subTest(attr=attr), patch.dict(target, attr):
                self.assertFalse(repair.apply(self.s, result))
        with patch.object(desk, 'load_duties', return_value={self.cid: {}}):
            self.assertFalse(repair.apply(self.s, result))
        with patch.dict(os.environ, DESK_AI_LIMITS='legacy=0'):
            self.assertFalse(repair.apply(self.s, result))
        self.assertEqual(self.current.read_bytes(), self.old)
        self.current.write_bytes(self.old + b'\n-- intervening update\n')
        self.assertFalse(repair.apply(self.s, result))

    def test_no_commit_on_compile_failure_and_stale_paper(self):
        before = copy.deepcopy(self.s)
        with patch.object(lc, 'check_formalisation', return_value={'ok': False}):
            failed = ai.second(self.s, self.cid)
        self.assertFalse(failed['ok'])
        desk.apply_ai(self.s, failed, write=True)
        with patch.object(ai, 'paper_source', return_value='different revision'), patch.object(lc, 'check_formalisation') as run:
            self.assertFalse(ai.second(self.s, self.cid)['ok'])
            run.assert_not_called()
        self.assertEqual(self.s, before)
        self.assertEqual(self.old, self.current.read_bytes())

    def test_file_error_does_not_retire_old_draft(self):
        result = self.checked()
        before = copy.deepcopy(self.s)
        files = set(self.root.iterdir())
        with patch.object(os, 'replace', side_effect=OSError), self.assertRaises(OSError):
            repair.apply(self.s, result)
        self.assertEqual(self.s, before)
        self.assertEqual(files, set(self.root.iterdir()))
        self.assertEqual(self.old, self.current.read_bytes())

    def test_preview_uses_real_namespace_and_never_builds_in_place(self):
        for value in ('0', '1'):
            with self.subTest(value=value), patch.dict(os.environ, LEAN_MCP=value, LEAN_LSP=value), \
                    patch.object(lc, 'compile_and_query', return_value=(False, ['invalid'], '', False)) as run:
                self.assertFalse(lc.check_formalisation('10s1', self.source, ['claim_1'], preview=True)['ok'])
                self.assertEqual(run.call_args[0][0], 'Audit.A10s1')
                self.assertIs(run.call_args[1]['build'], False)
                self.assertEqual(self.old, self.current.read_bytes())

    def test_cli_only_certifies_a_prepared_draft(self):
        src, out = self.root / 'input', self.root / 'out'
        args = [self.cid, '--copied-from', self.other, '--draft', str(src), '--out', str(out)]
        draft = {k: v for k, v in self.row.items() if k != 'repair'}
        with patch.object(desk, 'state', return_value=self.s), contextlib.redirect_stdout(io.StringIO()):
            src.write_text(json.dumps(dict(draft, provider='unknown')))
            self.assertEqual(repair.main(args), 2)
            self.assertFalse(out.exists())
            src.write_text(json.dumps(draft))
            self.assertEqual(repair.main(args), 0)
            self.assertEqual(json.loads(out.read_text()), self.row)
            self.assertEqual(repair.main(args), 2)
        self.assertEqual(self.old, self.current.read_bytes())

    def test_optional_write_uses_no_previous_source_and_never_retries_an_existing_draft(self):
        src, out = self.root / 'blind', self.root / 'record'
        args = [self.cid, '--copied-from', self.other, '--draft', str(src), '--out', str(out), '--write']
        with patch.object(desk, 'state', return_value=self.s), contextlib.redirect_stdout(io.StringIO()), \
                patch.object(repair.desk_peer, 'request_codebuddy', return_value=self.text) as ask:
            self.assertEqual(repair.main(args), 0)
            self.assertNotIn('∀ a : ℕ, a ≤ a+1', ask.call_args[0][0])
            self.assertNotIn('∀ k : ℕ, k ≠ k+1', ask.call_args[0][0])
            self.assertNotIn('equality case', ask.call_args[0][0])
            out.unlink()
            self.assertEqual(repair.main(args), 0)
            ask.assert_called_once()
        self.assertEqual(json.loads(out.read_text()), self.row)

    def test_false_positive_under_the_same_number_is_not_eligible(self):
        with patch.dict(self.c, label=self.twin['label']), patch.dict(self.b, label=self.twin['label']):
            with self.assertRaises(ValueError):
                repair.evidence(self.s, self.cid, self.other)
        with patch.dict(self.f, at='2026-12-01T10:20:00Z'), self.assertRaises(ValueError):
            repair.evidence(self.s, self.cid, self.other)
        other = self.root / 'Audit.A10s2'
        other.write_bytes(other.read_bytes().replace(b'import Mathlib', b'import Mathlib.Data.Nat.Basic'))
        with self.assertRaises(ValueError):
            repair.evidence(self.s, self.cid, self.other)

    def test_reviewed_rewrap_is_bound_to_both_exact_records(self):
        other = self.root / 'Audit.A10s2'
        header = 'import Mathlib\n\nset_option autoImplicit false\n'
        self.current.write_text(header + 'set_option maxHeartbeats 1000000\nnamespace Audit.A10s1\n\n'
                                'def claim_1 : Prop := ∀ k : ℕ, k ≠ k+1\n\nend Audit.A10s1\n')
        other.write_text(header + '\nnamespace Audit.A10s2\n\n'
                         'def claim_1 : Prop := ∀ k : ℕ, k ≠ k+1\n\nend Audit.A10s2\n')
        self.twin['original'] = 'equality in the second part'
        def key():
            return repair._evidence_key(self.s, *repair._linked(self.s, self.cid),
                                        *repair._linked(self.s, self.other))
        def rejected():
            with self.assertRaises(ValueError):
                repair.evidence(self.s, self.cid, self.other)
        rejected()
        snapshot = key()
        with patch.dict(repair._REVIEWED_REWRAPS, {(self.cid, self.other): snapshot}):
            self.assertEqual(repair.evidence(self.s, self.cid, self.other), snapshot)
            with patch.dict(self.twin, status='retired'):
                rejected()
            with patch.dict(self.twin, original='some other excerpt'):
                rejected()
            with patch.object(desk, 'load_duties', return_value={self.cid: {}}):
                rejected()
            with self.assertRaises(ValueError):
                repair.encode(self.s, self.cid, self.other, self.paper, self.text.replace(
                    'For all natural numbers, n is bounded by n+1.', self.b['original']))
            other.write_text(other.read_text() + '-- changed\n')
            rejected()
            with patch.dict(repair._REVIEWED_REWRAPS, {(self.cid, self.other): key()}):
                rejected()

    def test_unrelated_approval_cannot_replace_or_make_a_vote(self):
        result = self.checked()
        for bad in (dict(result, claim=self.other), dict(result, ok=1), dict(result, existing=False),
                    dict(result, repair='0' * 64)):
            self.assertFalse(repair.apply(self.s, bad))
        self.assertEqual(self.old, self.current.read_bytes())
        self.assertNotIn('second_corrected', self.c)

    def mismatch(self):
        self.c['result'].update(module='Sub.S17', kind='prove')
        self.proof = lc.module_path('Sub.S17')
        self.proof.write_text('theorem solution : True := trivial')
        self.entry = dict(previous=repair._mismatch_key(self.s, self.c, self.f, self.b),
                          location='Only the displayed upper bound', approved='')
        for target, data in ((repair._PAPER_SHA, {self.c['paper']: desk_draft.sha(self.paper)}),
                             (repair._REVIEWED_MISMATCHES, {self.cid: self.entry})):
            p = patch.dict(target, data)
            p.start()
            self.addCleanup(p.stop)
        self.row = repair.encode(self.s, self.cid, None, self.paper, self.text)
        self.entry['approved'] = repair.digest(self.row)
        self.configure([self.row])

    def test_confirmed_mismatch_only_updates_the_reviewed_second(self):
        self.mismatch()
        # 没有可用于证明串稿的来源条目，两条路径的凭据不能混用。
        self.twin.update(status='retired', equiv=[])
        with self.assertRaises(ValueError):
            repair.evidence(self.s, self.cid, self.other)
        old = copy.deepcopy(self.s)
        result = self.checked()
        desk.apply_ai(self.s, result, write=False)
        self.assertEqual(self.s, old)
        self.assertEqual(self.current.read_bytes(), self.old)
        desk.apply_ai(self.s, result, write=True)
        self.assertIn('n ≤ n + 1', self.current.read_text())
        self.assertEqual(self.c['second_corrected'], dict(at=self.f['at'], twin=None,
                         previous=self.entry['previous'], verified_draft=self.entry['approved']))
        self.assertNotIn('ai_equiv', self.c)
        self.assertEqual(self.c['result'], old['claims'][self.cid]['result'])
        self.assertEqual(self.c['status'], 'proved')
        self.assertEqual(self.c['equiv'], [])
        self.assertEqual(self.c['reviews'], [])
        self.assertEqual(self.s['claims'][self.other], old['claims'][self.other])
        self.assertFalse(repair.apply(self.s, result))

    def test_mismatch_cannot_be_extended_to_another_paper_or_proof(self):
        with self.assertRaises(ValueError):
            repair.evidence(self.s, self.cid, None)
        self.mismatch()
        result = self.checked()
        with self.assertRaises(ValueError):
            repair.encode(self.s, self.cid, None, self.paper + ' changed', self.text)
        with self.assertRaises(ValueError):
            repair.encode(self.s, self.cid, None, self.paper, self.text.replace('bounded', 'invented'))
        for item, change in [(self.c, dict(reviews=[dict(user='r')])), (self.c, dict(status='retired')),
                             (self.c, dict(judge_held={'votes': [{}]})), (self.c, dict(ai_equiv={'held': {'vote': 1}})),
                             (self.b, dict(original='other')), (self.b, dict(reviews=[{}])),
                             (self.entry, dict(approved='stale')), (self.c['result'], dict(kind='refute'))]:
            with self.subTest(change=change), patch.dict(item, change):
                self.assertFalse(repair.apply(self.s, result))
        for key in (self.cid, 'A10', 'A10s1', 'A10s1.claim_1'):
            with patch.object(desk, 'load_duties', return_value={key: {}}):
                self.assertFalse(repair.apply(self.s, result))
        self.proof.write_text('changed proof')
        self.assertFalse(repair.apply(self.s, result))
        self.assertEqual(self.current.read_bytes(), self.old)

    def test_different_valid_candidate_cannot_use_the_mismatch_approval(self):
        self.mismatch()
        result = self.checked()
        altered = repair.encode(self.s, self.cid, None, self.paper, self.text.replace('n ≤ n + 1', 'n < n + 1'))
        self.configure([altered])
        with patch.object(lc, 'check_formalisation') as run:
            self.assertFalse(ai.second(self.s, self.cid)['ok'])
            run.assert_not_called()
        self.assertFalse(repair.apply(self.s, dict(result, repair=repair.digest(altered))))
        self.assertEqual(self.current.read_bytes(), self.old)

    def test_verified_mismatch_cli_is_read_only_and_requires_the_reviewed_draft(self):
        self.mismatch()
        draft, out = self.root / 'draft', self.root / 'out'
        args = [self.cid, '--verified-mismatch', '--draft', str(draft), '--out', str(out)]
        with patch.object(desk, 'state', return_value=self.s), contextlib.redirect_stdout(io.StringIO()), \
                patch.object(repair.desk_peer, 'request_codebuddy') as ask:
            self.assertEqual(repair.main(args + ['--write']), 2)
            self.assertFalse(out.exists())
            draft.write_text(json.dumps({k: v for k, v in self.row.items() if k != 'repair'}))
            self.assertEqual(repair.main(args), 0)
            self.assertEqual(json.loads(out.read_text()), self.row)
            self.assertEqual(repair.main(args), 2)
            ask.assert_not_called()

    def test_only_located_prompts_retain_the_printed_proof_steps(self):
        paper = 'a' * 31000 + '\n' + r'\begin{proof}the requested step\end{proof}'
        provider = repair.desk_peer.PROVIDER
        standard = desk_draft.prompt(self.s, self.c, paper, provider)
        located = desk_draft.prompt(self.s, self.c, paper, provider, location='Only the displayed upper bound')
        self.assertNotIn('the requested step', standard)
        self.assertIn('the requested step', located)
        self.assertIn('Only the displayed upper bound', located)
        for private in ('∀ a : ℕ, a ≤ a+1', '∀ k : ℕ, k ≠ k+1', 'equality case'):
            self.assertNotIn(private, located)
