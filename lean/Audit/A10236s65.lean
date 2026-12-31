import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s65

def claim_1 : Prop :=
  ∀ (n p k : ℕ → ℕ) (δ : ℕ → ℝ) (κ ξ : ℝ),
    Filter.Tendsto n Filter.atTop Filter.atTop →
    0 ≤ κ →
    0 < ξ →
    ξ < 1 - 2 * κ →
    (∀ i, n i < p i) →
    (∀ i, 0 < δ i ∧ δ i < 1) →
    (∃ C0 : ℝ, 0 < C0 ∧ ∃ N0 : ℕ,
      ∀ i, N0 ≤ i → Real.log (p i : ℝ) ≤ C0 * (n i : ℝ) ^ ξ) →
    (∀ i,
      Int.floor ((δ i) ^ (k i) * (p i : ℝ)) < (n i : ℤ) ∧
      ∀ m : ℕ, m < k i →
        ¬ Int.floor ((δ i) ^ m * (p i : ℝ)) < (n i : ℤ)) →
    ∃ C1 C2 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ ∃ N : ℕ, ∀ i, N ≤ i →
        (k i : ℝ) ≤ C1 * (Real.log (p i : ℝ) / Real.log (n i : ℝ)) ∧
        (k i : ℝ) ≤ C2 * (n i : ℝ) ^ ξ

end Audit.A10236s65
