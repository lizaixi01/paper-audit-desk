import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10861s1

open scoped Classical

def claim_1 : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, Nat.Prime a) →
    (∃ α : ℝ, 0 < α ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ 2 ≤ n ∧
      α * (n : ℝ) / Real.log (n : ℝ) ≤
        (((Finset.Icc 1 n).filter (fun p => p ∈ A)).card : ℝ)) →
    ∃ x d : ℕ, 0 < d ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2*d ∈ A

end Audit.A10861s1
