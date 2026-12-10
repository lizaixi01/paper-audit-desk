import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1752

open scoped BigOperators

def productThrough (f : Nat → ℝ) (k : Nat) : ℝ :=
  ∏ j ∈ Finset.range (k+1), f j

def claim_1 : Prop :=
  ∀ y f g : Nat → ℝ, (∀ k, y (k+1) = f k * y k + g k) →
    ∃ s : Nat → ℝ, s 0 = 1 ∧ ∀ k, s (k+1)*productThrough f k = 1 ∧
      y (k+1) = (y 0 + ∑ i ∈ Finset.range (k+1), s (i+1)*g i)*productThrough f k

end Audit.A1752
