import Audit.A5435
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8880

theorem solution : Audit.A5435.claim_7 := by
  intro θ hθ
  refine ⟨10000 * θ, by positivity, ?_⟩
  intro A hA L S k d hL hS hk hcount hdeg
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k from Nat.le_trans (by decide) hk)
  have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have h : 10000 * θ * (L : ℝ) * Real.sqrt L ≤ (S : ℝ) * (k : ℝ) ^ 3 := by
    calc
      _ ≤ A * L * Real.sqrt L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
      _ ≤ (S : ℝ) * (k : ℝ) ^ 2 :=
        (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mp
          (le_trans (le_add_of_nonneg_right (by positivity)) hcount)
      _ ≤ (S : ℝ) * (k : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by decide)) (by positivity)
  refine hdeg.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  calc
    θ * (L : ℝ) ^ 2 = (1 / 10000 : ℝ) * Real.sqrt L *
        (10000 * θ * L * Real.sqrt L) := by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (L : ℝ) by positivity)
      calc
        _ = θ * L * (Real.sqrt L) ^ 2 := by rw [hs]; ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end Sub.S8880
