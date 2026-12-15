import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s27

def claim_1 : Prop :=
  ∀ (m n : ℕ) (k : ℕ) (X : Fin m → Fin n → ℝ)
    (β : ℕ → Fin m → ℝ),
    k ≤ m →
    β 0 = 0 →
    (∀ i : ℕ, i < k →
      (Function.support (β (i + 1))).ncard =
        (Function.support (β i)).ncard + 1 ∧
      Function.support (β i) ⊆ Function.support (β (i + 1))) →
    (Function.support (β k)).ncard = k

end Audit.A3651s27
