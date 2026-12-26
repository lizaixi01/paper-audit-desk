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
