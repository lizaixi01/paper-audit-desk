import Mathlib

set_option autoImplicit false

namespace Audit.A2399s1

def claim_1 : Prop :=
  ∀ (n : ℕ) (p t C : ℕ → ℝ),
    (∀ j ∈ Finset.Icc 1 n, 0 ≤ p j) →
    (∀ j ∈ Finset.Icc 1 n, 0 ≤ t j) →
    (∀ j ∈ Finset.Icc 1 n, t j = 1) →
    (∀ j ∈ Finset.Icc 1 n, j < n → p (j + 1) ≤ p j) →
    (∀ j ∈ Finset.Icc 1 n, C j = ∑ k ∈ Finset.Icc j n, (t k + p k)) →
    ((∑ j ∈ Finset.Icc 1 n, C j) = (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (1 + p j))) ∧
    ((∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (1 + p j)) = ((∑ j ∈ Finset.Icc 1 n, (j : ℝ)) + (∑ j ∈ Finset.Icc 1 n, p j))) ∧
    (((∑ j ∈ Finset.Icc 1 n, (j : ℝ)) + (∑ j ∈ Finset.Icc 1 n, p j)) = ((n : ℝ) * ((n : ℝ) + 1) / 2 + (∑ j ∈ Finset.Icc 1 n, p j)))

end Audit.A2399s1
