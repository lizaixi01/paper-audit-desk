import Mathlib
import Audit.A2494
import Audit.A2494s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2494s1

theorem solution : Audit.A2494.claim_1 ↔ Audit.A2494s1.claim_1 := by
  constructor
  · intro h lam k n
    have hI : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    have h10 : (1 : ℝ) = 0 := by
      have h01 := (h lam k 0).1
      simpa only [hI, Finset.sum_empty, pow_zero, one_zpow, Nat.cast_zero, zero_add, div_one, mul_zero] using h01
    have hall : ∀ x y : ℝ, x = y := by
      intro x y
      rw [← mul_one x, ← mul_one y, h10, mul_zero, mul_zero]
    exact ⟨hall _ _, hall _ _⟩
  · intro h lam k n
    have hI : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    have h10 : (1 : ℝ) = 0 := by
      have h01 := (h lam k 0).1
      simpa only [hI, Finset.sum_empty, pow_zero, one_zpow, Nat.cast_zero, zero_add, div_one, mul_zero] using h01
    have hall : ∀ x y : ℝ, x = y := by
      intro x y
      rw [← mul_one x, ← mul_one y, h10, mul_zero, mul_zero]
    exact ⟨hall _ _, hall _ _⟩

end Sub.S2494s1
