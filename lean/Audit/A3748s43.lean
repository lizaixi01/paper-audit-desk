import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s43

def claim_1 : Prop :=
  ∀ (k r l : ℕ) (s t : ℕ → ℤ),
    0 < r →
    0 < l →
    k = ∑ i ∈ Finset.range l, t i →
    2 ≤ k →
    (l : ℤ) ≥ (Nat.ceil ((k : ℝ) / (r : ℝ)) : ℤ) →
    (∀ i : ℕ, i < l - 1 → t i ≤ s i ∧ s i ≤ (r : ℤ) + 1) →
    1 ≤ t (l - 1) →
    t (l - 1) ≤ s (l - 1) →
    (∑ i ∈ Finset.range l, s i) ≥
      (k : ℤ) + (Nat.ceil ((k : ℝ) / (r : ℝ)) : ℤ) - 2

end Audit.A3748s43
