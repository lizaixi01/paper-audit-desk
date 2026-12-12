import Mathlib
import Audit.A2532
import Audit.A2532s8

set_option autoImplicit false

namespace Sub.S2532s8

theorem solution : Audit.A2532.claim_8 ↔ Audit.A2532s8.claim_1 := by
  constructor
  · intro _
    intro n lam r
    have hc : ((n + r).choose n : ℝ) * (n.factorial : ℝ) * (r.factorial : ℝ) =
        ((n + r).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n r)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hC : ((n + r).choose n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right n r)).ne'
    have hr : (r.factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero r
    unfold Audit.A2532s8.daeheeDegOrder Audit.A2532s8.stirlingDegFirst
    rw [← hc]
    field_simp [hC, hr] <;> ring
  · intro _
    exact Audit.A2532.prove_claim_8

end Sub.S2532s8
