import Mathlib
import Audit.A2686
import Audit.A2686s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s18

theorem solution : Audit.A2686.claim_18 ↔ Audit.A2686s18.claim_1 := by
  have h_half : ∀ x y : ℝ, ((2 : ℝ) ^ (30 : ℕ) * x * y) / 2 = (2 : ℝ) ^ (29 : ℕ) * x * y := by
    intro x y
    rw [show (30 : ℕ) = 29 + 1 by rfl, pow_succ, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    rw [mul_right_comm ((2 : ℝ) ^ (29 : ℕ)) 2 x,
        mul_right_comm ((2 : ℝ) ^ (29 : ℕ) * x) 2 y]
  unfold Audit.A2686.claim_18 Audit.A2686s18.claim_1
  constructor
  · intro h q hq
    change (q : ℝ) ^ (4 * (1024 * (q : ℝ) * Real.log (q : ℝ))) ≤
        Real.exp (((2 : ℝ) ^ (30 : ℕ) * (q : ℝ) * Real.log (q : ℝ) ^ (2 : ℕ)) / 2)
      ∧ Real.exp (((2 : ℝ) ^ (30 : ℕ) * (q : ℝ) * Real.log (q : ℝ) ^ (2 : ℕ)) / 2) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℕ) * (q : ℝ) * Real.log (q : ℝ) ^ (2 : ℕ))
    have hq1 : (1 : ℝ) < (q : ℝ) := by
      have hq1n : 1 < q := by omega
      exact_mod_cast hq1n
    have h' := h (q : ℝ) hq1
    rw [mul_comm 4 (1024 * (q : ℝ) * Real.log (q : ℝ)), h_half]
    exact h'
  · intro h q hq
    have h2 : ((2 : ℕ) : ℝ) ^ (4 * (1024 * ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ))) ≤
        Real.exp (((2 : ℝ) ^ (30 : ℕ) * ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)) / 2)
      ∧ Real.exp (((2 : ℝ) ^ (30 : ℕ) * ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)) / 2) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℕ) * ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ (2 : ℕ)) :=
      h 2 le_rfl
    have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast2, h_half] at h2
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hw2_pos : 0 < (2 : ℝ) * Real.log (2 : ℝ) ^ (2 : ℕ) :=
      mul_pos h2_pos (pow_pos hlog2_pos 2)
    have h2_1 := h2.1
    rw [Real.rpow_def_of_pos h2_pos] at h2_1
    have h2_1' : (4096 : ℝ) * ((2 : ℝ) * Real.log (2 : ℝ) ^ (2 : ℕ)) ≤
        (2 : ℝ) ^ (29 : ℕ) * ((2 : ℝ) * Real.log (2 : ℝ) ^ (2 : ℕ)) := by
      have htmp := Real.exp_le_exp.mp h2_1
      have hrew : Real.log (2 : ℝ) * (4 * (1024 * (2 : ℝ) * Real.log (2 : ℝ))) =
          (4096 : ℝ) * ((2 : ℝ) * Real.log (2 : ℝ) ^ (2 : ℕ)) := by ring
      rw [hrew, mul_assoc ((2 : ℝ) ^ (29 : ℕ)) (2 : ℝ)] at htmp
      exact htmp
    have hc1 : (4096 : ℝ) ≤ (2 : ℝ) ^ (29 : ℕ) :=
      le_of_mul_le_mul_right h2_1' hw2_pos
    have h2_2 := h2.2
    rw [Real.rpow_def_of_pos h2_pos] at h2_2
    have h2_2' : (2 : ℝ) ^ (29 : ℕ) * ((2 : ℝ) * Real.log (2 : ℝ) ^ (2 : ℕ)) ≤
        (Real.log (2 : ℝ) * (2 : ℝ) ^ (30 : ℕ)) * ((2 : ℝ) * Real.log (2 : ℝ) ^ (2 : ℕ)) := by
      have htmp := Real.exp_le_exp.mp h2_2
      rw [mul_assoc ((2 : ℝ) ^ (29 : ℕ)) (2 : ℝ),
          mul_assoc ((2 : ℝ) ^ (30 : ℕ)) (2 : ℝ),
          ← mul_assoc (Real.log (2 : ℝ))] at htmp
      exact htmp
    have hc2 : (2 : ℝ) ^ (29 : ℕ) ≤ Real.log (2 : ℝ) * (2 : ℝ) ^ (30 : ℕ) :=
      le_of_mul_le_mul_right h2_2' hw2_pos
    have hq_pos : 0 < q := by linarith
    have hwq_nonneg : 0 ≤ q * Real.log q ^ (2 : ℕ) :=
      mul_nonneg (le_of_lt hq_pos) (sq_nonneg (Real.log q))
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos hq_pos]
      apply Real.exp_le_exp.mpr
      have hrew : Real.log q * ((1024 * q * Real.log q) * 4) =
          (4096 : ℝ) * (q * Real.log q ^ (2 : ℕ)) := by ring
      rw [hrew, mul_assoc ((2 : ℝ) ^ (29 : ℕ)) q]
      exact mul_le_mul_of_nonneg_right hc1 hwq_nonneg
    · rw [Real.rpow_def_of_pos h2_pos]
      apply Real.exp_le_exp.mpr
      rw [mul_assoc ((2 : ℝ) ^ (29 : ℕ)) q,
          mul_assoc ((2 : ℝ) ^ (30 : ℕ)) q,
          ← mul_assoc (Real.log (2 : ℝ))]
      exact mul_le_mul_of_nonneg_right hc2 hwq_nonneg

end Sub.S2686s18
