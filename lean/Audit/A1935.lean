import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1935

noncomputable def moment {n : Nat} (w x : Fin n → ℝ) (k : Nat) : ℝ :=
  ∑ i, w i*(x i)^k

noncomputable def occupancySlope (a p p₁ p₂ : ℝ) : ℝ :=
  p₁/p + a*p₂/p - a*p₁^2/p^2

def claim_1 : Prop :=
  ∀ (n : Nat) (w x : Fin n → ℝ) (a p p₁ p₂ : ℝ),
    0 < a → 0 < p → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    moment w x 1 = a*p₁/p →
    moment w x 2 = a^2*p₂/p + a*p₁/p →
    occupancySlope a p p₁ p₂ = (moment w x 2 - (moment w x 1)^2)/a ∧
    0 ≤ occupancySlope a p p₁ p₂

end Audit.A1935
