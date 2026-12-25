import Mathlib.Data.Bool.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9536s5

-- The repeated bit among three bits (paper L390-391).
def majorityBit (u v w : Bool) : Bool :=
  (u && v) || (u && w) || (v && w)

-- Lemma 5. The inputs to both one-shot boxes and the final output are local.
-- [REPAIR] SAFE_GENERALIZATION: require a fixed deterministic, nonadaptive protocol,
-- as in L471-486 and L497-502. Its existence suffices even if adaptive use is allowed.
-- [REPAIR] SAFE_GENERALIZATION: require correctness on every pair of output pairs
-- satisfying the perfect XOR laws. This covers the uniform local randomness of
-- L181-197 pointwise without restricting the law or giving either party its peer's bit.
def claim_1 : Prop :=
  ∃ (a₁ a₂ b₁ b₂ : Bool → Bool → Bool → Bool)
    (outA outB : Bool → Bool → Bool → Bool → Bool → Bool),
    ∀ (x₁ x₂ x₃ y₁ y₂ y₃ r₁ s₁ r₂ s₂ : Bool),
      (r₁ ^^ s₁) = (a₁ x₁ x₂ x₃ && b₁ y₁ y₂ y₃) →
      (r₂ ^^ s₂) = (a₂ x₁ x₂ x₃ && b₂ y₁ y₂ y₃) →
      (outA x₁ x₂ x₃ r₁ r₂ ^^ outB y₁ y₂ y₃ s₁ s₂) =
        majorityBit (x₁ ^^ y₁) (x₂ ^^ y₂) (x₃ ^^ y₃)

-- pcc_cert:
--   cid: 'A0.claim_1'
--   target_span:
--     start_line: 489
--     end_line: 491
--     claimed_quote: 'Nonlocal majority can be computed using only two (perfect) nonlocal boxes.'
--   target_proof_span:
--     start_line: 493
--     end_line: 516
--     claimed_quote: 'Let $x_1$, $x_2$, $x_3$ be Alice''s input and $y_1$, $y_2$, $y_3$ be Bob''s.'
--   context_spans:
--     - start_line: 181
--       end_line: 200
--       claimed_quote: 'the outputs is always equal to the logical \textsc{and} of the'
--       role: 'def'
--     - start_line: 309
--       end_line: 319
--       claimed_quote: 'Communication is not allowed during a distributed computation.'
--       role: 'conv'
--     - start_line: 382
--       end_line: 393
--       claimed_quote: 'The \emph{nonlocal majority} problem consists in computing the distributed majority of'
--       role: 'def'
--     - start_line: 444
--       end_line: 460
--       claimed_quote: 'The computation of $a$ and $b$ must be achieved without any communication'
--       role: 'def'
--     - start_line: 462
--       end_line: 487
--       claimed_quote: 'Using two nonlocal boxes, Alice and Bob can compute distributed bits \mbox{$a''\oplus b''$} and'
--       role: 'def'
--   atom_map:
--     - lean_atom: 'majorityBit u v w := (u && v) || (u && w) || (v && w)'
--       kind: 'def'
--       tex_lines: 'L390-L391'
--       status: 'EQUIV'
--     - lean_atom: '∃ (a₁ a₂ b₁ b₂ : Bool → Bool → Bool → Bool)'
--       kind: 'quantifier'
--       tex_lines: 'L471-L484'
--       status: 'EQUIV'
--     - lean_atom: '(outA outB : Bool → Bool → Bool → Bool → Bool → Bool)'
--       kind: 'quantifier'
--       tex_lines: 'L497-L502'
--       status: 'EQUIV'
--     - lean_atom: '∀ (x₁ x₂ x₃ y₁ y₂ y₃ : Bool)'
--       kind: 'quantifier'
--       tex_lines: 'L383-L392'
--       status: 'EXACT'
--     - lean_atom: '∀ (r₁ s₁ r₂ s₂ : Bool)'
--       kind: 'quantifier'
--       tex_lines: 'L181-L197'
--       status: 'EQUIV'
--     - lean_atom: '(r₁ ^^ s₁) = (a₁ x₁ x₂ x₃ && b₁ y₁ y₂ y₃)'
--       kind: 'hypothesis'
--       tex_lines: 'L189-L191'
--       status: 'EXACT'
--     - lean_atom: '(r₂ ^^ s₂) = (a₂ x₁ x₂ x₃ && b₂ y₁ y₂ y₃)'
--       kind: 'hypothesis'
--       tex_lines: 'L482-L484'
--       status: 'EXACT'
--     - lean_atom: '(outA x₁ x₂ x₃ r₁ r₂ ^^ outB y₁ y₂ y₃ s₁ s₂) = majorityBit (x₁ ^^ y₁) (x₂ ^^ y₂) (x₃ ^^ y₃)'
--       kind: 'conclusion'
--       tex_lines: 'L383-L392'
--       status: 'EXACT'
--   disclosed_repairs:
--     - kind: 'SAFE_GENERALIZATION'
--       lean_atom: '∃ a₁ a₂ b₁ b₂ outA outB'
--       tex_lines: 'L471-L486, L497-L502'
--       justification: 'The proof supplies a deterministic parallel strategy. Requiring one strengthens existence without excluding any input.'
--     - kind: 'SAFE_GENERALIZATION'
--       lean_atom: '∀ r₁ s₁ r₂ s₂, XOR laws → correctness'
--       tex_lines: 'L181-L197, L482-L486'
--       justification: 'Pointwise success on the entire perfect support implies success with the stipulated locally uniform random outputs.'
--   domain_audit_table:
--     - lean_symbol: 'x₁ x₂ x₃ y₁ y₂ y₃'
--       lean_universe: 'six arbitrary Bool values'
--       paper_universe_in_proof: 'two private triples of bits'
--       tex_lines: 'L383-L392'
--     - lean_symbol: 'a₁ a₂ b₁ b₂'
--       lean_universe: 'four local Bool³ → Bool maps'
--       paper_universe_in_proof: 'two one-shot input bits per participant'
--       tex_lines: 'L471-L484'
--     - lean_symbol: 'r₁ s₁ r₂ s₂'
--       lean_universe: 'Bool outputs with one parity law per pair'
--       paper_universe_in_proof: 'perfect box outcomes with uniform local bits'
--       tex_lines: 'L181-L197'
--     - lean_symbol: 'outA outB'
--       lean_universe: 'two local Bool⁵ → Bool maps'
--       paper_universe_in_proof: 'own triple and two own outcomes only, no communication'
--       tex_lines: 'L497-L502'
--     - lean_symbol: 'majorityBit'
--       lean_universe: 'Bool³ → Bool'
--       paper_universe_in_proof: 'most frequent distributed bit'
--       tex_lines: 'L388-L391'

end Audit.A9536s5
