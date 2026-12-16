import Mathlib
import Audit.A3385
import Audit.A3385s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3385s2

theorem solution : Audit.A3385.claim_2 ↔ Audit.A3385s2.claim_1 := by
  have key1 : ∀ (m s : ℕ) (k : Fin s → ℕ),
      Audit.A3385.probSplit m k =
        (1 / (m : ℝ) ^ m) *
          ((Nat.factorial m : ℝ) / ∏ i, (Nat.factorial (k i) : ℝ)) *
          ∏ i, ((k i : ℝ) ^ (k i)) := by
    intro m s k
    unfold Audit.A3385.probSplit
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have key2 : ∀ (m s : ℕ) (k : Fin s → ℕ),
      Audit.A3385.probBij m *
          ∏ i, (((k i : ℝ) ^ (k i)) / (Nat.factorial (k i) : ℝ)) =
        ((Nat.factorial m : ℝ) / (m : ℝ) ^ m) *
          ∏ i, (((k i : ℝ) ^ (k i)) / (Nat.factorial (k i) : ℝ)) := by
    intro m s k
    rfl
  unfold Audit.A3385.claim_2 Audit.A3385s2.claim_1
  constructor
  · intro h m s k hk
    rw [← key1 m s k, ← key2 m s k]
    exact h m s k hk
  · intro h m s k hk
    rw [key1 m s k, key2 m s k]
    exact h m s k hk

end Sub.S3385s2
