"""蕴含、等价作用域的提醒不直接决定论文或提交者的对错。"""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ai_desk
import ci
import desk_scope as gate
import lean_check
import lean_desk as desk
import pcc_v51


class ScopeGate(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.form = self.root / 'Audit.A123'
        self.form.write_text('def claim_1 : Prop := ∀ a b c : Prop, a → b ↔ c\n'
                             'def claim_2 : Prop := ∀ a b c : Prop, a → (b ↔ c)\n')
        self.proof = self.root / 'Sub.S42'
        self.proof.write_text('theorem example_proof : True := True.intro')
        self.k = 'A123.claim_1'
        self.c = dict(id=self.k, form='A123', user='alice', paper='1234.56789', label='Theorem 1',
                      status='refuted', reports=[], reviews=[dict(verdict='ok', pcc_action='CLEAN_EXACT',
                                                                   pcc_version='5.1', user=desk.AI_USER)],
                      result=dict(module='Sub.S42', user='bob', issue=42), severity='实质性')
        self.s = dict(claims={self.k: self.c}, forms={'A123': dict(id='A123', user='alice', paper=self.c['paper'],
                                                                  version='v1', issue=123)})
        for ctx in (patch.object(desk, 'load_duties', return_value={}),
                    patch.object(lean_check, 'module_path', side_effect=lambda name: self.root / name),
                    patch.dict(os.environ, {gate.VARIABLE: ''})):
            ctx.start()
            self.addCleanup(ctx.stop)
        self.row = gate.prepare(self.s, self.c)
        self.a = dict(provider='first', model='deepseek-v4', verdict='problem', note='Guard lost')
        self.b = dict(provider='other', model='qwen3', verdict='problem', note='Wrong scope')

    def start(self):
        os.environ[gate.VARIABLE] = json.dumps([self.row])
        self.assertEqual(gate.apply(self.s), [self.k])
        self.assertEqual(gate.apply(self.s), [])

    def decide(self, reviews):
        return desk.apply_ai(self.s, dict(kind='misformal', claim=self.k, reviews=reviews,
                                          review_key=desk.review_key(self.s, self.c, 'misformal')))

    def test_hint_not_a_verdict(self):
        for src in ('H → B ↔ C', 'H -> B <-> C', '∀ x, H x → (P x ∧ R x) ↔ Q x'):
            self.assertTrue(gate.ambiguous(src))
            self.assertTrue(any('IFF_PRECEDENCE' in w for w in pcc_v51.static_scan_disproof(src, '')[0]))
        for src in ('H → (B ↔ C)', '(H → B) ↔ C', 'B ↔ (H → C)', 'H → ∀ x, P x ↔ Q x',
                    '∀ (f : A → B), P f ↔ Q f', 'H → /- comment /- ↔ -/ -/ R', 'a → b -- ↔ c'):
            self.assertFalse(gate.ambiguous(src), src)
        with self.assertRaises(ValueError):
            gate.prepare(self.s, dict(self.c, id='A123.claim_2'))
        self.assertEqual(gate.apply(self.s), [])
        self.assertEqual(self.c['reports'], [])

    def test_reject_changed_missing_or_duplicate_requests(self):
        for v in ('?', '{}', '[123]', json.dumps([self.row]*2), json.dumps([dict(self.row, key='fake')]),
                  json.dumps([dict(self.row, note='replace review')])):
            os.environ[gate.VARIABLE] = v
            self.assertEqual(gate.apply(self.s), [])
        os.environ[gate.VARIABLE] = json.dumps([self.row])
        for meta in ({'judge': {'passed': True}}, {'judge_held': {'votes': [self.a]}}, {'checked': True},
                     {'reports': [dict(status='open')]}, {'status': 'retired'}, {'severity_by': 'maintainer'}):
            with patch.dict(self.c, meta):
                self.assertEqual(gate.apply(self.s), [])
        with patch.object(desk, 'load_duties', return_value={self.k: {}}):
            self.assertEqual(gate.apply(self.s), [])
        with patch.dict(self.s['forms']['A123'], {'version': 'v2'}):
            self.assertEqual(gate.apply(self.s), [])
        self.proof.write_text('updated')
        self.assertEqual(gate.apply(self.s), [])

    def test_hold_stale_judge_not_points_and_do_not_hide_from_review_queue(self):
        self.assertIn(self.c, ai_desk.todo(self.s)[2])
        before = desk.credits(self.s)
        self.start()
        self.assertEqual(before, desk.credits(self.s))
        self.assertTrue(gate.pending(self.c))
        self.assertFalse(ci.published(self.c, self.s['claims']))
        self.assertNotIn(self.c, ai_desk.todo(self.s)[2])
        self.assertIn(self.c, ai_desk.misformal_todo(self.s))
        stale = dict(kind='judge', claim=self.k, held=dict(votes=[self.a]), error='error')
        self.assertTrue(desk.stale_peer_reply(self.s, stale))
        self.assertEqual(desk.apply_ai(self.s, stale), [])
        self.assertNotIn('judge_tries', self.c)
        self.assertEqual(self.c['status'], 'refuted')
        self.assertEqual(self.c['reports'][0]['user'], desk.AI_USER)

    def test_require_independent_decisions_no_auto_credit(self):
        self.start()
        for votes in ([self.a], [self.a, self.a], [self.a, dict(self.b, model='deepseek-v3')],
                      [self.a, dict(self.b, provider='first')], [self.a, dict(self.b, note='')], [{}]):
            self.assertEqual(self.decide(votes), [])
            self.assertEqual(self.c['status'], 'refuted')
        self.c['reports'][0]['at'] = '2020-01-01T00:00:00Z'
        self.assertTrue(self.decide([self.a, self.b]))
        self.assertEqual(self.c['status'], 'retired')
        self.assertFalse(any(r['kind'] == 'correct' for r in desk.credits(self.s)))

    def test_checked_readback_reopens_judge_and_cannot_repeat(self):
        self.start()
        ok = dict(self.b, verdict='ok', checklist=dict.fromkeys(desk.CHECKLIST, True),
                  readback='Independent statement readback. ' * 12)
        self.decide([ok])
        self.assertFalse(gate.pending(self.c))
        self.assertIn(self.c, ai_desk.todo(self.s)[2])
        self.assertEqual(gate.apply(self.s), [])
        self.assertEqual(len(self.c['reports']), 1)

    def test_cli_not_inherited_from_issue_or_proof(self):
        with patch.object(desk, 'state', return_value=self.s):
            out = self.root / 'receipt.json'
            args = [self.k, '--out', str(out)]
            self.assertEqual(gate.main(['prepare', *args]), 0)
            self.assertEqual(gate.main(['check', *args]), 0)
            self.assertEqual(gate.main(['prepare', *args]), 1)
            self.assertEqual(gate.apply(self.s), [])
            self.form.write_text('def claim_1 : Prop := True')
            self.assertEqual(gate.main(['check', *args]), 1)


if __name__ == '__main__':
    unittest.main()
