import Mathlib
import Audit.A3776
import Audit.A3776s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3776s7

private theorem project_agrees {k d : ℕ} (Q : Audit.A3776.GrSign k d) (x : Fin d → ℝ) :
    Audit.A3776.grSignProjection Q x = (Audit.A3776s7.constructQ k d Q).mulVec x := by
  funext i
  unfold Audit.A3776.grSignProjection
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  unfold Audit.A3776s7.constructQ
  by_cases h : Q i j = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

private theorem sign_card (k d : ℕ) : Fintype.card (Audit.A3776.GrSign k d) = 2 ^ (k * d) := by
  unfold Audit.A3776.GrSign
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm d k]

private theorem probability_agrees {n k d : ℕ} (v : Fin n → Fin d → ℝ) (ε : ℝ) :
    ((Audit.A3776.grJLSampleSpace (k := k) v ε).card : ℝ) / Fintype.card (Audit.A3776.GrSign k d) =
    Audit.A3776s7.uniformProb k d {ω | ∀ i j : Fin n,
      (1 - ε) * Audit.A3776s7.sqnorm d (v i - v j) ≤
        Audit.A3776s7.sqnorm k ((Audit.A3776s7.constructQ k d ω).mulVec (v i) -
          (Audit.A3776s7.constructQ k d ω).mulVec (v j)) ∧
        Audit.A3776s7.sqnorm k ((Audit.A3776s7.constructQ k d ω).mulVec (v i) -
          (Audit.A3776s7.constructQ k d ω).mulVec (v j)) ≤
          (1 + ε) * Audit.A3776s7.sqnorm d (v i - v j)} := by
  classical
  unfold Audit.A3776s7.uniformProb
  rw [sign_card, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  rw [Set.ncard_eq_toFinset_card]
  apply congrArg Finset.card
  ext Q
  unfold Audit.A3776.grJLSampleSpace
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ Q), Set.Finite.mem_toFinset]
  unfold Audit.A3776.grJLEvent
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [project_agrees Q (v i), project_agrees Q (v j)]
  rfl

private theorem log_base_order (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 from zero_lt_two)
  rw [show (2 : ℝ) - 1 = 1 from sub_eq_iff_eq_add.mpr one_add_one_eq_two.symm] at h2
  apply (le_div_iff₀ (Real.log_pos one_lt_two)).2
  exact mul_le_of_le_one_right (Real.log_nonneg (Nat.one_le_cast.mpr hn)) h2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3776.claim_7 ↔ Audit.A3776s7.claim_1 := by
  unfold Audit.A3776.claim_7 Audit.A3776.grPrintedJL Audit.A3776s7.claim_1
  constructor
  · intro first n d hn ε hε v k hk hbound
    rw [← probability_agrees]
    exact first Real.log (Or.inl rfl) n d k v ε hn hk hε hbound
  · intro second L hL n d k v ε hn hk hε hbound
    have hNatLog : 24 * Real.log (n : ℝ) / ε ^ 2 ≤ (k : ℝ) := by
      rcases hL with rfl | rfl
      · exact hbound
      · exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (log_base_order n hn) (Nat.cast_nonneg 24))
          (sq_nonneg ε)).trans hbound
    rw [probability_agrees]
    exact second n d hn ε hε v k hk hNatLog

end Sub.S3776s7
