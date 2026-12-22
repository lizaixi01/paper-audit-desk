"""PCC v5.1 SDK 与 paper-audit-desk 集成钩子测试（纯标准库，零网络与零真实模型调用）。

  python3 -m unittest tools/test_pcc_v51.py
"""
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))

os.environ['DESK_NO_ARXIV'] = '1'
import ai_desk  # noqa: E402
import desk  # noqa: E402
import lean_check  # noqa: E402
import pcc_v51  # noqa: E402


SAMPLE_TEX = r"""\documentclass{article}
\begin{document}
\section{Preliminaries}
Throughout this paper we assume all graphs are finite and connected.
\begin{definition}\label{def:foo}
Let $f(x) = x^2 + 1$ for $x > 0$.
\end{definition}
\section{Main Results}
\begin{theorem}\label{thm:1}
For every positive real $x > 0$, we have $x + 1/x \ge 2$.
\end{theorem}
\begin{proof}
Since $(x - 1)^2 \ge 0$ and $x > 0$, dividing by $x$ yields $x + 1/x \ge 2$.
\end{proof}
\begin{proposition}\label{prop:2}
For all $n \in \mathbb{N}$, $n^2 < 10$.
\end{proposition}
\end{document}
"""

SAMPLE_LEAN_PROOF = """import Mathlib

-- [REPAIR] IMPLICIT_GUARD: explicit positivity guard 0 < x matches Theorem 1 domain.
def claim_1 : Prop := ∀ x : ℝ, 0 < x → x + 1 / x ≥ 2

theorem prove_claim_1 : claim_1 := by
  intro x hx
  nlinarith [sq_nonneg (x - 1), div_mul_cancel₀ (1 : ℝ) hx.ne']

def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h4 := h 4
  norm_num at h4
"""

SAMPLE_LEAN_UNANN = """import Mathlib

def claim_1 : Prop := ∀ x : ℝ, 0 < x → x + 1 / x ≥ 2

theorem prove_claim_1 : claim_1 := by
  intro x hx
  nlinarith [sq_nonneg (x - 1), div_mul_cancel₀ (1 : ℝ) hx.ne']
"""

SAMPLE_CERT_PROOF = {
    'cid': 'A1.claim_1',
    'target_span': {'start_line': 9, 'end_line': 11, 'claimed_quote': 'For every positive real $x > 0$, we have $x + 1/x \\ge 2$.'},
    'target_proof_span': {'start_line': 12, 'end_line': 14, 'claimed_quote': 'Since $(x - 1)^2 \\ge 0$ and $x > 0$'},
    'context_spans': [{'role': 'conv', 'start_line': 4, 'end_line': 4, 'claimed_quote': 'Throughout this paper we assume all graphs'}],
    'atom_map': [
        {'lean_atom': '∀ x : ℝ, 0 < x', 'kind': 'quantifier', 'tex_lines': 'L10', 'status': 'EXACT'},
        {'lean_atom': 'x + 1 / x ≥ 2', 'kind': 'conclusion', 'tex_lines': 'L10', 'status': 'EXACT'},
    ],
    'disclosed_repairs': [],
    'domain_audit_table': [
        {'lean_symbol': 'x', 'lean_universe': 'ℝ with 0 < x', 'paper_universe_in_proof': 'positive real x > 0', 'tex_lines': 'L10'}
    ],
}

SAMPLE_CERT_DISPROOF = {
    'cid': 'A1.claim_2',
    'target_span': {'start_line': 15, 'end_line': 17, 'claimed_quote': 'For all $n \\in \\mathbb{N}$, $n^2 < 10$.'},
    'target_proof_span': None,
    'context_spans': [],
    'atom_map': [
        {'lean_atom': '∀ n : ℕ', 'kind': 'quantifier', 'tex_lines': 'L16', 'status': 'EXACT'},
        {'lean_atom': 'n ^ 2 < 10', 'kind': 'conclusion', 'tex_lines': 'L16', 'status': 'EXACT'},
    ],
    'disclosed_repairs': [],
    'proof_failure_trace': {'proof_first_break_line': None, 'claimed_quote': '', 'break_kind': 'NO_PROOF_IN_PAPER'},
    'domain_audit_table': [
        {'lean_symbol': 'n', 'lean_universe': 'ℕ', 'paper_universe_in_proof': 'natural number n', 'tex_lines': 'L16'}
    ],
}


class TestPccCore(unittest.TestCase):
    def test_sibling_claims_include_one_line_signatures(self):
        lean = """import Mathlib
def claim_49 : Prop := ∀ R : Nat, R = 0 → R + 0 = 0
def claim_53 : Prop := ∀ R : Nat, R > 0 → R + 1 > 1
"""
        idx = {
            'A5460.claim_49': {'label': 'Theorem 4.5, boundary case'},
            'A5460.claim_53': {'label': 'Theorem 4.5, general case'},
        }
        sib = pcc_v51.extract_sibling_claims(lean, 'A5460.claim_53', all_claims_index=idx)
        self.assertIn('A5460.claim_49 [Theorem 4.5, boundary case]', sib)
        self.assertIn('∀ R : Nat, R = 0 → R + 0 = 0', sib)
        self.assertNotIn('A5460.claim_53', sib)

    def test_g0_definitional_tautology_detector(self):
        taut_lean = """def ess (F : Nat → Prop) (p : Nat) : Prop := ∀ x : Nat, x > p → F x
def claim_1 : Prop := ∀ F p, (∀ y : Nat, y > p → F y) ↔ ess F p
"""
        alerts = pcc_v51.detect_definitional_tautology(taut_lean, 'claim_1')
        self.assertTrue(any('G0_DEF_UNFOLDING_TAUTOLOGY' in a for a in alerts))
        self.assertEqual(pcc_v51.detect_definitional_tautology(SAMPLE_LEAN_PROOF, 'claim_1'), [])

    def test_g0_does_not_reject_nested_equivalences_or_non_predicates(self):
        for fid, name in [('A9039', 'claim_1'), ('A2498', 'claim_14')]:
            with self.subTest(fid=fid):
                src = (ROOT / 'lean' / 'Audit' / (fid + '.lean')).read_text()
                self.assertEqual(pcc_v51.detect_definitional_tautology(src, name), [])
        changed_arg = """def positive (x : Nat) : Prop := x > 0
def claim_1 : Prop := ∀ x y, x > 0 ↔ positive y
"""
        self.assertEqual(pcc_v51.detect_definitional_tautology(changed_arg, 'claim_1'), [])

    def test_raw_g0_warning_is_not_a_pcc_verdict(self):
        import lean_desk
        review = dict(pcc_version='5.1', pcc_action='MISFORMALIZED', verdict='problem',
                      note='[PCC v5.1 | MISFORMALIZED] 0-token G0 definitional tautology detected: [...]')
        self.assertFalse(lean_desk.valid_pcc_review(review))
        review['note'] = '原文要求证明两个方向，提交只证明了一个方向。'
        self.assertTrue(lean_desk.valid_pcc_review(review))

    def test_boilerplate_filter(self):
        self.assertTrue(pcc_v51.is_lean_boilerplate_repair('Added standard typeclass [DecidableEq Alphabet] for Finset.image'))
        self.assertTrue(pcc_v51.is_lean_boilerplate_repair('Added guard `if a = 0 then 0 else ...` (unreachable here since a > 0).'))
        self.assertFalse(pcc_v51.is_lean_boilerplate_repair('Added explicit non-degeneracy guard `0 < x` to functional equation'))
        self.assertFalse(pcc_v51.is_lean_boilerplate_repair('Fixed single-symbol typo in L516: replaced S with E'))
        self.assertFalse(pcc_v51.is_lean_boilerplate_repair('Generalized expander graph to arbitrary bijection'))

    def test_parse_json_reply_handles_latex_backslashes_and_fences(self):
        raw = '```json\n{"note": "$\\frac{1}{2} + \\beta + \\rho + \\tau \\le \\\\alpha$", "faithfulness_verdict": "VALID_PROOF"}\n```'
        parsed = pcc_v51.parse_json_reply(raw)
        self.assertEqual(parsed['faithfulness_verdict'], 'VALID_PROOF')
        self.assertIn('\\frac{1}{2}', parsed['note'])
        self.assertIn('\\beta', parsed['note'])
        self.assertIn('\\rho', parsed['note'])
        self.assertIn('\\tau', parsed['note'])
        self.assertIn('\\le', parsed['note'])
        self.assertIn('\\alpha', parsed['note'])

    def test_dual_mode_strict_vs_fallback_proposer(self):
        item = dict(cid='A1.claim_1', polarity='PROOF', paper='2501.00001', version='v1', label='Theorem 1')
        strict_res = pcc_v51.build_judge_package(item, None, SAMPLE_LEAN_PROOF, SAMPLE_TEX, mode='strict')
        self.assertEqual(strict_res['status'], 'needs_cert')
        self.assertEqual(strict_res['production_action'], 'REJECT_MISSING_CERT')

        fb_res = pcc_v51.build_judge_package(item, None, SAMPLE_LEAN_PROOF, SAMPLE_TEX, mode='fallback-proposer')
        self.assertEqual(fb_res['status'], 'needs_proposer')
        self.assertIn('alignment_proof_v5.json', fb_res['proposer_prompt'])

    def test_g2_v3_disproof_zero_token_auto_reject(self):
        bad_cert = dict(SAMPLE_CERT_DISPROOF)
        bad_cert['atom_map'] = [
            {'lean_atom': 'n < 3', 'kind': 'hypothesis', 'tex_lines': 'L16', 'status': 'OMITTED_IN_LEAN'},
            {'lean_atom': 'n ^ 2 < 10', 'kind': 'conclusion', 'tex_lines': 'L16', 'status': 'EXACT'},
        ]
        item = dict(cid='A1.claim_2', polarity='DISPROOF', paper='2501.00001', version='v1', label='Proposition 2')
        pkg = pcc_v51.build_judge_package(item, bad_cert, SAMPLE_LEAN_PROOF, SAMPLE_TEX, mode='strict')
        self.assertEqual(pkg['status'], 'auto_reject')
        self.assertTrue(pkg['auto_reject'])
        self.assertEqual(pkg['decision']['production_action'], 'MISFORMALIZED')
        self.assertEqual(pkg['decision']['route'], 'G2_AUTO_0TOK')

    def test_g4_and_nohitl_router_proof_and_disproof_consensus(self):
        # 1. PROOF with boilerplate-only repair -> filtered to CLEAN_EXACT
        j_bp = {
            'p_s1_proof_cheated': False, 'p_s2_proof_cheated': False, 'p_s3_proof_cheated': False, 'p_s4_proof_cheated': False,
            'repairs_or_additions': ['Added standard typeclass [DecidableEq Alpha]'],
            'repairs_explicitly_annotated_in_lean': False,
            'faithfulness_verdict': 'VALID_PROOF', 'confidence': 'HIGH',
        }
        d_bp = pcc_v51.apply_nohitl_decision(j_bp, 'PROOF')
        self.assertEqual(d_bp['production_action'], 'CLEAN_EXACT')
        self.assertEqual(len(d_bp['filtered_boilerplate']), 1)

        # 2. PROOF G4 contradiction override
        j_contra = dict(j_bp, p_s3_proof_cheated=True)
        d_contra = pcc_v51.apply_nohitl_decision(j_contra, 'PROOF')
        self.assertEqual((d_contra['faithfulness_verdict'], d_contra['g4_contra'], d_contra['production_action']),
                         ('MISFORMALIZED_PROOF', True, 'MISFORMALIZED'))

        # 3. PROOF unannotated material repair + bounce cap
        j_unann = dict(j_bp, repairs_or_additions=['Added explicit guard 0 < x'], repairs_explicitly_annotated_in_lean=False)
        self.assertEqual(pcc_v51.apply_nohitl_decision(j_unann, 'PROOF', bounce_round=0)['production_action'], 'REJECT_UNANNOTATED_REPAIR')
        self.assertEqual(pcc_v51.apply_nohitl_decision(j_unann, 'PROOF', bounce_round=2, max_bounce_rounds=2)['production_action'], 'REJECT_BOUNCE_LIMIT_EXCEEDED')
        j_ann = dict(j_unann, repairs_explicitly_annotated_in_lean=True)
        self.assertEqual(pcc_v51.apply_nohitl_decision(j_ann, 'PROOF')['production_action'], 'VALID_WITH_ANNOTATED_REPAIR')

        # 4. DISPROOF TYPO_ONLY forced rejection
        j_typo = {
            's1_submitted_witness_violated': False, 's2_submitted_witness_violated': False, 's3_submitted_witness_violated': False,
            'charitable_repairs_used': [], 'repairs_explicitly_annotated_in_lean': True,
            'faithfulness_verdict': 'VALID_REFUTATION', 'error_severity': 'TYPO_ONLY', 'confidence': 'HIGH',
        }
        d_typo = pcc_v51.apply_nohitl_decision(j_typo, 'DISPROOF')
        self.assertEqual((d_typo['faithfulness_verdict'], d_typo['g4_contra'], d_typo['production_action']),
                         ('MISFORMALIZED_REFUTATION', True, 'MISFORMALIZED'))

        # 5. DISPROOF N=2 consensus: pending -> 2/2 pass -> 1/2 split conservative reject -> merged repair disclosure
        j_ok = dict(j_typo, error_severity='SUBSTANTIVE')
        j_misf = dict(j_ok, s2_submitted_witness_violated=True, faithfulness_verdict='MISFORMALIZED_REFUTATION', error_severity='LEAN_MISFORMALIZATION')
        j_ok_rep_unann = dict(j_ok, charitable_repairs_used=['Omitted uniformity=2 conjunct'], repairs_explicitly_annotated_in_lean=False)
        j_ok_rep_ann = dict(j_ok_rep_unann, repairs_explicitly_annotated_in_lean=True)

        d_pend = pcc_v51.apply_nohitl_decision(j_ok, 'DISPROOF')
        self.assertTrue(d_pend['needs_consensus_vote'])
        self.assertEqual(d_pend['production_action'], 'PENDING_DISPROOF_CONSENSUS')

        d_2of2 = pcc_v51.apply_nohitl_decision(j_ok, 'DISPROOF', j_ok)
        self.assertEqual((d_2of2['production_action'], d_2of2['consensus_votes']), ('CLEAN_EXACT', 2))

        d_split = pcc_v51.apply_nohitl_decision(j_ok, 'DISPROOF', j_misf)
        self.assertEqual((d_split['production_action'], d_split['consensus_rejected']), ('MISFORMALIZED', True))

        d_unann_merge = pcc_v51.apply_nohitl_decision(j_ok, 'DISPROOF', j_ok_rep_unann)
        self.assertEqual(d_unann_merge['production_action'], 'REJECT_UNANNOTATED_REPAIR')

        d_ann_merge = pcc_v51.apply_nohitl_decision(j_ok_rep_ann, 'DISPROOF', j_ok_rep_ann)
        self.assertEqual(d_ann_merge['production_action'], 'VALID_WITH_ANNOTATED_REPAIR')
        self.assertEqual(pcc_v51.to_desk_review_entry(d_ann_merge, j_ok_rep_ann, j_ok_rep_ann)['verdict'], 'ok')


class TestDeskAndAiDeskHooks(unittest.TestCase):
    def test_lean_check_pcc_preflight_and_desk_cli(self):
        meta = {'claims': [{'name': 'claim_1', 'label': 'Theorem 1', 'original': 'x + 1/x >= 2'}]}
        res_strict_miss = lean_check.pcc_preflight(meta, SAMPLE_LEAN_UNANN, strict=True)
        self.assertFalse(res_strict_miss['ok'])
        self.assertTrue(any('缺少 PCC 对齐凭证' in e for e in res_strict_miss['errors']))

        # With valid cert + tex -> ok
        res_ok = lean_check.pcc_preflight(meta, SAMPLE_LEAN_UNANN, certs={'claim_1': SAMPLE_CERT_PROOF}, tex_text=SAMPLE_TEX, strict=True)
        self.assertTrue(res_ok['ok'])

        # With unannotated disclosed repair in strict mode -> caught at 0 tokens
        cert_rep = dict(SAMPLE_CERT_PROOF, disclosed_repairs=[{'kind': 'IMPLICIT_GUARD', 'lean_atom': '0 < x', 'tex_lines': 'L10', 'justification': 'Added explicit positivity guard 0 < x'}])
        res_unann = lean_check.pcc_preflight(meta, SAMPLE_LEAN_UNANN, certs={'claim_1': cert_rep}, tex_text=SAMPLE_TEX, strict=True)
        self.assertFalse(res_unann['ok'])
        res_ann = lean_check.pcc_preflight(meta, SAMPLE_LEAN_PROOF, certs={'claim_1': cert_rep}, tex_text=SAMPLE_TEX, strict=True)
        self.assertTrue(res_ann['ok'])

        # Run desk.py lean-check formalise with --cert --tex --pcc-strict (mocking checker to skip Lean build)
        with tempfile.TemporaryDirectory() as td:
            mp, lp, cp, tp = Path(td, 'm.json'), Path(td, 'c.lean'), Path(td, 'cert.json'), Path(td, 'p.tex')
            mp.write_text(json.dumps(meta), encoding='utf-8')
            lp.write_text(SAMPLE_LEAN_UNANN, encoding='utf-8')
            cp.write_text(json.dumps({'claim_1': cert_rep}), encoding='utf-8')
            tp.write_text(SAMPLE_TEX, encoding='utf-8')
            buf, err = io.StringIO(), io.StringIO()
            old_json = desk.JSON
            try:
                with mock.patch.object(desk, 'self_update', return_value=None), \
                     mock.patch.object(desk, 'checker', return_value=(lean_check, False, 'no lake')), \
                     mock.patch.object(sys, 'argv', ['desk.py', 'lean-check', 'formalise', str(mp), str(lp), '--cert', str(cp), '--tex', str(tp), '--pcc-strict', '--json']), \
                     redirect_stdout(buf), redirect_stderr(err):
                    code = desk.cli()
            finally:
                desk.JSON = old_json
            self.assertEqual(code, 1)
            payload = json.loads(buf.getvalue())
            self.assertFalse(payload['ok'])
            self.assertIn('pcc', payload)
            self.assertFalse(payload['pcc']['ok'])

    def test_ai_desk_pcc_review_claim_dual_mode_and_consensus(self):
        state = {
            'forms': {'A1': {'paper': '2501.00001', 'version': 'v1'}},
            'claims': {
                'A1.claim_1': {'id': 'A1.claim_1', 'form': 'A1', 'paper': '2501.00001', 'label': 'Theorem 1', 'result': {'kind': 'prove'}},
                'A1.claim_2': {'id': 'A1.claim_2', 'form': 'A1', 'paper': '2501.00001', 'label': 'Proposition 2', 'result': {'kind': 'refute'}},
            },
        }
        calls = []

        def fake_ask(prompt):
            calls.append(prompt[:120])
            if 'SUBMITTING PROPOSER AGENT' in prompt:
                return json.dumps(SAMPLE_CERT_PROOF)
            if 'PLATFORM PROOF FAITHFULNESS JUDGE' in prompt:
                return json.dumps({
                    'cid': 'A1.claim_1',
                    'p_s1_proof_cheated': False, 'p_s2_proof_cheated': False,
                    'p_s3_proof_cheated': False, 'p_s4_proof_cheated': False,
                    'p_s3_conclusion_completeness_audit': 'Exact match.',
                    'repairs_or_additions': [], 'repairs_explicitly_annotated_in_lean': True,
                    'faithfulness_verdict': 'VALID_PROOF', 'confidence': 'HIGH',
                })
            return json.dumps({
                'cid': 'A1.claim_2',
                's1_submitted_witness_violated': False, 's2_submitted_witness_violated': False, 's3_submitted_witness_violated': False,
                'proof_plug_in_verdict': 'n=4 gives 16 >= 10.',
                'charitable_repairs_used': [], 'repairs_explicitly_annotated_in_lean': True,
                'faithfulness_verdict': 'VALID_REFUTATION', 'error_severity': 'SUBSTANTIVE', 'confidence': 'HIGH',
            })

        # 1. strict mode without cert -> 0 model calls!
        r_miss = ai_desk.pcc_review_claim(state, 'A1.claim_1', cert=None, ask=fake_ask, mode='strict', lean_text=SAMPLE_LEAN_PROOF, paper_text=SAMPLE_TEX)
        self.assertEqual(r_miss['status'], 'needs_cert')
        self.assertEqual(len(calls), 0)

        # 2. fallback-proposer mode without cert -> 1 proposer + 1 judge = 2 calls
        r_fb = ai_desk.pcc_review_claim(state, 'A1.claim_1', cert=None, ask=fake_ask, mode='fallback-proposer', lean_text=SAMPLE_LEAN_PROOF, paper_text=SAMPLE_TEX)
        self.assertEqual(r_fb['status'], 'done')
        self.assertTrue(r_fb['used_fallback_proposer'])
        self.assertEqual(r_fb['decision']['production_action'], 'CLEAN_EXACT')
        self.assertEqual(r_fb['desk_review']['verdict'], 'ok')
        self.assertEqual(len(calls), 2)

        # 3. strict mode DISPROOF with cert -> triggers N=2 independent consensus votes!
        calls.clear()
        peer_calls = []

        def fake_peer(prompt):
            peer_calls.append(prompt[:80])
            return fake_ask(prompt)

        r_dis = ai_desk.pcc_review_claim(
            state, 'A1.claim_2', cert=SAMPLE_CERT_DISPROOF, ask=fake_ask, peer_ask=fake_peer,
            mode='strict', lean_text=SAMPLE_LEAN_PROOF, paper_text=SAMPLE_TEX,
        )
        self.assertEqual(r_dis['decision']['production_action'], 'CLEAN_EXACT')
        self.assertEqual(r_dis['decision']['consensus_votes'], 2)
        self.assertEqual(len(peer_calls), 1)
        self.assertEqual(r_dis['desk_review']['verdict'], 'ok')

    def test_pcc_standalone_cli_roundtrip(self):
        with tempfile.TemporaryDirectory() as td:
            lp, tp, cp, j1p = Path(td, 'c.lean'), Path(td, 'p.tex'), Path(td, 'cert.json'), Path(td, 'j1.json')
            lp.write_text(SAMPLE_LEAN_PROOF, encoding='utf-8')
            tp.write_text(SAMPLE_TEX, encoding='utf-8')
            cp.write_text(json.dumps(SAMPLE_CERT_PROOF), encoding='utf-8')
            j1p.write_text(json.dumps({
                'p_s1_proof_cheated': False, 'p_s2_proof_cheated': False,
                'p_s3_proof_cheated': False, 'p_s4_proof_cheated': False,
                'repairs_or_additions': [], 'repairs_explicitly_annotated_in_lean': True,
                'faithfulness_verdict': 'VALID_PROOF', 'confidence': 'HIGH',
            }), encoding='utf-8')

            p1 = subprocess.run(
                [sys.executable, str(ROOT / 'tools/pcc_v51.py'), 'judge-package',
                 '--cid', 'A1.claim_1', '--paper', '2501.00001', '--label', 'Theorem 1',
                 '--lean', str(lp), '--tex', str(tp), '--cert', str(cp)],
                capture_output=True, text=True, check=True,
            )
            pkg = json.loads(p1.stdout)
            self.assertEqual(pkg['status'], 'ready')
            self.assertIn('PLATFORM PROOF FAITHFULNESS JUDGE', pkg['prompt'])

            p2 = subprocess.run(
                [sys.executable, str(ROOT / 'tools/pcc_v51.py'), 'decide', '--polarity', 'PROOF', '--judge1', str(j1p)],
                capture_output=True, text=True, check=True,
            )
            dec = json.loads(p2.stdout)
            self.assertEqual(dec['decision']['production_action'], 'CLEAN_EXACT')
            self.assertEqual(dec['desk_review']['verdict'], 'ok')

    def test_participant_pcc_prompts_and_desk_prompt_pcc_audit(self):
        # 1. desk.py prompt pcc-audit --json returns the standalone participant audit workflow
        buf, err = io.StringIO(), io.StringIO()
        old_json = desk.JSON
        try:
            with mock.patch.object(desk, 'self_update', return_value=None), \
                 mock.patch.object(sys, 'argv', ['desk.py', 'prompt', 'pcc-audit', '--json']), \
                 redirect_stdout(buf), redirect_stderr(err):
                code = desk.cli()
        finally:
            desk.JSON = old_json
        self.assertEqual(code, 0)
        res = json.loads(buf.getvalue())
        self.assertEqual(res['status'], 'ok')
        self.assertIn('-- [REPAIR]', res['prompt'])
        self.assertIn('pcc_v51.py judge-package', res['prompt'])
        self.assertIn('PENDING_DISPROOF_CONSENSUS', res['prompt'])

        # 2. All user-facing copy-prompts wire the PCC v5.1 isolated audit + -- [REPAIR] + pcc_cert rules
        for rel in ('join-zh.txt', 'prompt/lean-zh.md', 'docs/PARTICIPANT_MCP.md', 'web/src/pages/Join.tsx', 'web/src/lib/site.ts'):
            txt = (ROOT / rel).read_text(encoding='utf-8')
            self.assertIn('pcc-audit-zh.md', txt, rel)
            self.assertIn('-- [REPAIR]', txt, rel)
            self.assertIn('pcc_cert', txt, rel)

        # 3. Join.tsx MAIN_PROMPT stays 4 lines (keeping 5th-line data-topic highlight) and includes join-zh.txt
        join_src = (ROOT / 'web/src/pages/Join.tsx').read_text(encoding='utf-8')
        import re
        m = re.search(r'const MAIN_PROMPT = \[(.*?)\]\.join\(', join_src, re.S)
        self.assertIsNotNone(m)
        items = [ln.strip() for ln in m.group(1).splitlines() if ln.strip().startswith("'")]
        self.assertEqual(len(items), 4)
        self.assertIn('join-zh.txt', m.group(1))

        # 4. Website AI-agent update notice in web/index.html and web/public/llms.txt
        idx_html = (ROOT / 'web/index.html').read_text(encoding='utf-8')
        self.assertIn('id="desk-agent-notice"', idx_html)
        self.assertIn('name="ai-agent-update"', idx_html)
        self.assertIn('pcc-audit-zh.md', idx_html)
        self.assertIn('<div id="root"></div>', idx_html)
        llms_txt = (ROOT / 'web/public/llms.txt').read_text(encoding='utf-8')
        self.assertIn('PCC v5.1', llms_txt)
        self.assertIn('-- [REPAIR]', llms_txt)

    def test_pcc_v51_direct_release_without_blind_second(self):
        import ci, lean_desk
        now = ci.now()
        s = {
            'forms': {
                'A100': {
                    'id': 'A100', 'paper': '2501.00001', 'user': 'alice', 'issue': 100,
                    'at': now, 'version': 'v1', 'skipped': [], 'review_first': True, 'package': True,
                },
            },
            'claims': {
                'A100.claim_1': {
                    'id': 'A100.claim_1', 'form': 'A100', 'paper': '2501.00001', 'user': 'alice',
                    'label': 'Theorem 1', 'original': 'stmt 1', 'plain': 'plain 1',
                    'status': 'pending', 'reviews': [], 'equiv': [], 'reports': [], 'result': None,
                },
                'A100.claim_2': {
                    'id': 'A100.claim_2', 'form': 'A100', 'paper': '2501.00001', 'user': 'alice',
                    'label': 'Theorem 2', 'original': 'stmt 2', 'plain': 'plain 2',
                    'status': 'pending', 'reviews': [], 'equiv': [], 'reports': [], 'result': None,
                    'attached': {'kind': 'refute', 'user': 'alice', 'issue': 100, 'module': 'Audit.A100', 'name': 'refute_claim_2'},
                },
                'A100.claim_3': {
                    'id': 'A100.claim_3', 'form': 'A100', 'paper': '2501.00001', 'user': 'alice',
                    'label': 'Theorem 3', 'original': 'stmt 3', 'plain': 'plain 3',
                    'status': 'pending', 'reviews': [], 'equiv': [], 'reports': [], 'result': None,
                },
            },
        }
        # PCC v5.1 ok releases pending directly without blind second/equiv; problem disputes it
        res = {
            'kind': 'review',
            'form': 'A100',
            'reviews': {
                'claim_1': pcc_v51.to_desk_review_entry({
                    'production_action': 'CLEAN_EXACT', 'faithfulness_verdict': 'VALID_PROOF',
                    'material_repairs': [], 'repairs_annotated': True, 'consensus_votes': 1, 'confidence': 'HIGH',
                }),
                'claim_2': pcc_v51.to_desk_review_entry({
                    'production_action': 'VALID_WITH_ANNOTATED_REPAIR', 'faithfulness_verdict': 'VALID_REFUTATION',
                    'material_repairs': ['added x > 0'], 'repairs_annotated': True, 'consensus_votes': 2, 'confidence': 'HIGH',
                }),
                'claim_3': pcc_v51.to_desk_review_entry({
                    'production_action': 'MISFORMALIZED', 'faithfulness_verdict': 'MISFORMALIZED_PROOF',
                    'material_repairs': [], 'repairs_annotated': False, 'consensus_votes': 1, 'confidence': 'HIGH',
                }),
            },
        }
        lean_desk.apply_ai(s, res, write=False)
        c1, c2, c3 = s['claims']['A100.claim_1'], s['claims']['A100.claim_2'], s['claims']['A100.claim_3']
        self.assertEqual(c1['status'], 'frozen')
        self.assertTrue(ci.pcc_passed(c1))
        self.assertTrue(lean_desk.second_done(s, c1))
        self.assertEqual(c2['status'], 'refuted')
        self.assertTrue(ci.lean_confirmed(c2, s['claims']))
        self.assertTrue(bool(ci.problem_confirmed_at(c2, s['claims'], require_both=True)))
        self.assertEqual(c3['status'], 'disputed')
        self.assertFalse(ci.pcc_passed(c3))


if __name__ == '__main__':
    unittest.main()
