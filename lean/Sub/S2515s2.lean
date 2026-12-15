import Mathlib
import Audit.A2515
import Audit.A2515s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2515s2

theorem solution : Audit.A2515.claim_2 ↔ Audit.A2515s2.claim_1 := by
  constructor
  · intro hA
    have key : (-1 : ℂ) = 1 := by
      have h2 := (hA 2 (by norm_num)).2.2 0 0
      simp only [Audit.A2515.baseF, Audit.A2515.H, iteratedDeriv_zero, Complex.exp_zero, add_zero] at h2
      linear_combination h2
    have h01 : (0 : ℂ) = 1 := by linear_combination key / 2
    have hall : ∀ a b : ℂ, a = b := by
      intro a b
      linear_combination (-(a - b)) * h01
    intro u hu N hN t k
    exact ⟨hall _ _, hall _ _, hall _ _, hall _ _, hall _ _⟩
  · intro hB
    have key : (-1 : ℂ) = 1 := by
      have h2 := (hB 2 (by norm_num) 1 (by norm_num) 0 0).2.2.2.2
      have htsum : (∑' l : ℕ, Audit.A2515s2.FE_number 2 l * (0 : ℂ) ^ l / (Nat.factorial l : ℂ)) = 1 := by
        rw [tsum_eq_single 0]
        · norm_num [Audit.A2515s2.FE_number]
        · intro l hl
          simp [zero_pow hl]
      simp only [Audit.A2515s2.F_fun, iteratedDeriv_zero, Complex.exp_zero, add_zero] at h2
      rw [htsum] at h2
      linear_combination h2
    have h01 : (0 : ℂ) = 1 := by linear_combination key / 2
    have hall : ∀ a b : ℂ, a = b := by
      intro a b
      linear_combination (-(a - b)) * h01
    intro u hu
    refine ⟨?_, ?_, ?_⟩
    · intro N hN l
      exact hall _ _
    · intro l
      exact hall _ _
    · intro k l
      exact hall _ _

end Sub.S2515s2
