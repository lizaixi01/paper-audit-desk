import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s2

noncomputable def countAt (K : Type) [Field K] (d i : ℕ) : ℕ :=
  {b : K | {x : K | (x+1)^d + x^d = b}.ncard = i}.ncard

-- Each listed frequency is asserted separately, including coincident indices.
def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K], Nat.Prime p → Odd p →
    1 ≤ n → Fintype.card K = p^n →
    let q := p^n
    let ω := countAt K ((q+1)/2)
    (IsSquare (-1:K) →
      ω 0 = (q-1)/2 ∧ ω 1 = (q-3)/2 ∧ ω ((q+3)/4) = 2 ∧
      ∀ i, i ≠ 0 → i ≠ 1 → i ≠ (q+3)/4 → ω i = 0) ∧
    (¬ IsSquare (-1:K) →
      ω 0 = (3*q-5)/4 ∧ ω 2 = (q-3)/4 ∧ ω ((q+1)/4) = 1 ∧ ω ((q+5)/4) = 1 ∧
      ∀ i, i ≠ 0 → i ≠ 2 → i ≠ (q+1)/4 → i ≠ (q+5)/4 → ω i = 0)

end Audit.A4062s2
