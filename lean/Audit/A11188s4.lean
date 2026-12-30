import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11188s4

open Finset

def claim_1 : Prop :=
  ∀ (u S lam : ℕ → ℝ), (∀ i, 0 ≤ u i) → Monotone S →
    u 0 ^ 2 ≤ S 0 → (∀ i, 0 ≤ lam i) →
    (∀ k : ℕ, 1 ≤ k → u k ^ 2 ≤ S k + ∑ i ∈ Icc 1 k, lam i * u i) →
    ∀ k : ℕ, 1 ≤ k →
      u k ≤ (1 / 2) * (∑ i ∈ Icc 1 k, lam i) +
        Real.sqrt (S k + ((1 / 2) * (∑ i ∈ Icc 1 k, lam i)) ^ 2)

end Audit.A11188s4
