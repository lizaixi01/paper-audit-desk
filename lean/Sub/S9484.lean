import Mathlib
import Audit.A9478
import Audit.A9478s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9484

lemma ne_zero_iff {n : ℕ} (x : Fin n → ℝ) : x ≠ 0 ↔ ¬ ∀ i, x i = 0 := by
  constructor
  · intro hx hall
    apply hx
    funext i
    exact hall i
  · intro hx h
    apply hx
    intro i
    exact congrFun h i

lemma smul_iff {n : ℕ} (x y : Fin n → ℝ) (α : ℝ) :
    x = α • y ↔ ∀ i, x i = α * y i := by
  constructor
  · intro h i
    simpa using congrFun h i
  · intro h
    funext i
    exact h i

theorem solution : Audit.A9478.claim_1 ↔ Audit.A9478s1.claim_1 := by
  unfold Audit.A9478.claim_1 Audit.A9478s1.claim_1 Audit.A9478.lpNorm1910 Audit.A9478s1.pNorm
  simp only [ne_zero_iff, smul_iff]
  constructor
  · intro h n p x y hp hx hy
    exact h n p x y hx hy hp
  · intro h n p x y hx hy hp
    exact h n p x y hp hx hy

end Sub.S9484
