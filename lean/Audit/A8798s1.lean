import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8798s1

open Classical in
def claim_1 : Prop :=
  ∀ (P : Set ℕ), (∀ p ∈ P, Nat.Prime p) → ∀ x : ℕ,
    |∑ n ∈ Finset.Icc 1 x,
      if n ∈ Submonoid.closure P then
        (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)
      else 0| ≤ 1

end Audit.A8798s1
