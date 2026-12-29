import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10862s1

def claim_1 : Prop :=
  ∃ C N₀ : ℕ, 1 < C ∧ 3 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = z) →
      (A.card : ℝ) ≤ (C : ℝ) * ((N : ℝ) * (Real.log (Real.log (N : ℝ)))^5 /
        Real.log (N : ℝ))

end Audit.A10862s1
