import Mathlib
import Audit.A2492
import Audit.A2492s1

set_option autoImplicit false

namespace Sub.S2492s1

theorem solution : Audit.A2492.claim_1 ↔ Audit.A2492s1.claim_1 := by
  have hnot : ¬ Audit.A2492s1.claim_1 := by
    intro h
    have h2 := (h 1 0 0 2 one_ne_zero (by omega)).2.1
    have hb : Audit.A2492s1.bCoeff 0 1 0 2 = 1 := by
      unfold Audit.A2492s1.bCoeff
      simp
    have hber : Audit.A2492s1.berStarCoeff 0 (-2 : ℝ) = 1 / 2 := by
      unfold Audit.A2492s1.berStarCoeff
      simp
    have hs0 : Audit.A2492s1.stirlingSecondFun 0 0 = 1 := by
      have hc0 : Nat.choose 0 0 = 1 := rfl
      have hf0 : Nat.factorial 0 = 1 := rfl
      unfold Audit.A2492s1.stirlingSecondFun
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [hc0, hf0]
    have hs2 : Audit.A2492s1.stirlingSecondFun 2 2 = 1 := by
      have hc0 : Nat.choose 2 0 = 1 := rfl
      have hc1 : Nat.choose 2 1 = 2 := rfl
      have hc2 : Nat.choose 2 2 = 1 := rfl
      have hf2 : Nat.factorial 2 = 2 := rfl
      unfold Audit.A2492s1.stirlingSecondFun
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [hc0, hc1, hc2, hf2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add] at h2
    norm_num [hb, hber, hs0, hs2] at h2
  constructor
  · intro hh
    exact absurd hh Audit.A2492.refute_claim_1
  · intro hh
    exact absurd hh hnot

end Sub.S2492s1
