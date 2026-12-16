import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s43

def claim_1 : Prop :=
  ∀ (k r ell Ssize : ℕ) (s t : ℕ → ℕ),
    0 < r →
    2 ≤ k →
    1 ≤ ell →
    (∑ i ∈ Finset.Icc 1 ell, t i) = k →
    (∑ i ∈ Finset.Icc 1 (ell - 1), t i) ≤ k - 2 →
    ⌈(k : ℚ) / (r : ℚ)⌉₊ ≤ ell →
    (∀ i ∈ Finset.Icc 1 ell, t i ≤ r) →
    (∀ i ∈ Finset.Icc 1 (ell - 1), s i ≤ r + 1 ∧ t i + 1 ≤ s i) →
    1 ≤ t ell →
    t ell ≤ s ell →
    Ssize = ∑ i ∈ Finset.Icc 1 ell, s i →
    Ssize ≥ (∑ i ∈ Finset.Icc 1 (ell - 1), (t i + 1)) + t ell ∧
      (∑ i ∈ Finset.Icc 1 (ell - 1), (t i + 1)) + t ell =
        k + ⌈(k : ℚ) / (r : ℚ)⌉₊ - 2

end Audit.A3755s43
