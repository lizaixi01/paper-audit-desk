import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s43

def ceilDivKR (k r : ℕ) : ℕ :=
  Nat.ceil ((k : ℚ) / (r : ℚ))

def claim_1 : Prop :=
  ∀ (k r ell : ℕ) (s t : ℕ → ℕ) (cardS : ℕ),
    0 < r →
    1 ≤ ell →
    (ceilDivKR k r : ℤ) ≤ (ell : ℤ) →
    (∑ i ∈ Finset.Icc 1 ell, (t i : ℤ)) = (k : ℤ) →
    (∀ i ∈ Finset.Icc 1 (ell - 1), (s i : ℤ) ≤ (r : ℤ) + 1) →
    (∀ i ∈ Finset.Icc 1 (ell - 1), (t i : ℤ) ≤ (s i : ℤ) - 1) →
    1 ≤ (t ell : ℤ) →
    (t ell : ℤ) ≤ (s ell : ℤ) →
    (cardS : ℤ) = ∑ i ∈ Finset.Icc 1 ell, (s i : ℤ) →
    (cardS : ℤ) = ∑ i ∈ Finset.Icc 1 ell, (s i : ℤ) ∧
    (∑ i ∈ Finset.Icc 1 ell, (s i : ℤ)) ≥
      (∑ i ∈ Finset.Icc 1 (ell - 1), ((t i : ℤ) + 1)) + (t ell : ℤ) ∧
    ((∑ i ∈ Finset.Icc 1 (ell - 1), ((t i : ℤ) + 1)) + (t ell : ℤ) =
      (k : ℤ) + (ceilDivKR k r : ℤ) - 2)

end Audit.A3806s43
