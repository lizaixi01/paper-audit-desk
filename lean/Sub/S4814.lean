import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Audit.A2004
import Audit.A2004s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4814

/-- For any upper bound, failure over the reals implies failure at the
    integral cutoff itself, which lies in the restricted domain. -/
theorem cutoffEquiv (b : ℝ) (k : ℕ) (hk : 1 < k) :
    (∀ x : ℝ, x - 1 ≤ b → x < (k : ℝ)) ↔
    (∀ n : ℕ, 1 < n → (n : ℝ) - 1 ≤ b → (n : ℝ) < (k : ℝ)) := by
  constructor
  · intro h n _ hn
    exact h n hn
  · intro h x hx
    apply lt_of_not_ge
    intro hle
    have hcut : (k : ℝ) - 1 ≤ b := (sub_le_sub hle (le_refl (1 : ℝ))).trans hx
    exact (lt_irrefl (k : ℝ)) (h k hk hcut)

theorem solution : Audit.A2004.claim_1 ↔ Audit.A2004s1.claim_1 := by
  have h := cutoffEquiv Audit.A2004.printedBound (10 ^ 103) (by decide)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end Sub.S4814
