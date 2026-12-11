import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1969

noncomputable def weight (d p : ℝ) : ℝ := (d-1)*p-d-1

def claim_1 : Prop :=
  ∀ (n : Nat) (d k delta f₁ : ℝ) (p f : Fin n → ℝ),
    d*(d+1)*k = 2*(f₁ + ∑ i, p i*f i) →
    d*(d-1)*k = 2*(f₁ + ∑ i, f i)+2*delta-2*d →
    (d+1)*delta+2*f₁ = d*(d+1) + ∑ i, weight d (p i) * f i

def claim_2 : Prop :=
  (∀ d p : ℝ, 4 ≤ d → 2 ≤ p → 0 < weight d p) ∧
    weight 3 2 = 0 ∧ (∀ p : ℝ, 2 < p → 0 < weight 3 p)

def claim_3 : Prop :=
  ∀ (d n : Nat) (g : Fin n → ℝ) (delta : ℝ),
    (∀ i, 0 ≤ g i) → delta = (∑ i, g i) / ((d-1).factorial : ℝ) → 0 ≤ delta

end Audit.A1969
