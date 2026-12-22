import Audit.A3749
import Audit.A3749s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9431

open scoped BigOperators

private theorem relation_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] :
    Audit.A3749.auditRelationCount A B R =
      ((A ×ˢ B).filter (fun p => R p.1 p.2)).card := by
  classical
  simp only [Audit.A3749.auditRelationCount, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  congr 2
  funext a
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : R a b <;> simp [h]

private theorem triple_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] :
    Audit.A3749.auditTripleCount A B R =
      (((A ×ˢ A) ×ˢ B).filter
        (fun p => p.1.1 ≠ p.1.2 ∧ R p.1.1 p.2 ∧ R p.1.2 p.2)).card := by
  classical
  unfold Audit.A3749.auditTripleCount
  trans ∑ b ∈ B, ((A ×ˢ A).filter
    (fun p => p.1 ≠ p.2 ∧ R p.1 b ∧ R p.2 b)).card
  · apply Finset.sum_congr rfl
    intro b hb
    congr 1
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    tauto
  · simp only [Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]

-- [REPAIR] DOMAIN_EXTENSION: Both existing formalizations include the harmless
-- boundary B = ∅, X = 0. The printed ratios X / |B| assume |B| > 0.
-- On this extra boundary the count and totalized real quotient are both zero.
-- The equivalence below preserves the full positive-denominator statement;
-- it does not use this boundary to claim a counterexample or to omit any case.
theorem solution : Audit.A3749.claim_12 ↔ Audit.A3749s12.claim_1 := by
  classical
  constructor
  · intro h
    obtain ⟨C, c, hC, hc, h⟩ := h 1 (by norm_num)
    let k := max C 1
    have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨k, c * k ^ 2, hk, mul_pos hc (sq_pos_of_pos hk), ?_⟩
    intro α β _ _ A B R _ X hBX hcount
    have hX : 0 ≤ X := (Nat.cast_nonneg B.card).trans hBX
    have hCX : C * (B.card : ℝ) ≤ k * X :=
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg B.card)).trans
        (mul_le_mul_of_nonneg_left hBX hk.le)
    have hR : 1 * (k * X) ≤ (Audit.A3749.auditRelationCount A B R : ℝ) := by
      simpa only [one_mul, relation_count] using hcount
    have hh := h α β A B R (k * X) (mul_nonneg hk.le hX) hCX hR
    rw [triple_count] at hh
    convert hh using 1; ring
  · rintro ⟨a, b, ha, hb, h⟩ c₀ hc₀
    let k := c₀ / a
    have hk : 0 < k := div_pos hc₀ ha
    refine ⟨a / c₀, b * k ^ 2, div_pos ha hc₀, mul_pos hb (sq_pos_of_pos hk), ?_⟩
    intro α β A B R X hX hBX hcount
    have hB : (B.card : ℝ) ≤ k * X := by
      have hh := mul_le_mul_of_nonneg_left hBX hk.le
      have hcancel : k * (a / c₀) = 1 := by dsimp [k]; field_simp
      rw [← mul_assoc, hcancel, one_mul] at hh
      exact hh
    have hscale : a * (k * X) = c₀ * X := by dsimp [k]; field_simp
    have hR : a * (k * X) ≤ (((A ×ˢ B).filter (fun p => R p.1 p.2)).card : ℝ) := by
      rw [hscale]
      simpa only [relation_count A B R] using hcount
    have hh := h α β A B R (k * X) hB hR
    rw [← triple_count A B R] at hh
    convert hh using 1; ring

end Sub.S9431
