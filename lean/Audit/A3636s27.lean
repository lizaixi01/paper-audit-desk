import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s27

noncomputable def parityIndicator (r : ℕ) : ℝ :=
  if r % 2 = 0 then 0 else 1

noncomputable def cylindricalEigenvalue (m n r₁ : ℕ) (i j : ℕ) : ℝ :=
  2 * (Real.cos (((2 : ℝ) * i - parityIndicator r₁) * Real.pi / m) +
    Real.cos ((2 : ℝ) * j * Real.pi / (n + 1)))

noncomputable def cylindricalLaplacianEigenvalue (m n r₁ : ℕ) (i j : ℕ) : ℝ :=
  2 * (2 -
    Real.cos (((2 : ℝ) * i - parityIndicator r₁) * Real.pi / m) +
    Real.cos ((2 : ℝ) * j * Real.pi / n))

noncomputable def cylindricalEnergy (m n r₁ : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    |Real.cos (((2 : ℝ) * (i + 1) - parityIndicator r₁) * Real.pi / m) +
      Real.cos ((2 : ℝ) * (j + 1) * Real.pi / (n + 1))|

noncomputable def cylindricalLaplacianEnergy (m n r₁ : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    |1 - 1 / (n : ℝ) -
      Real.cos (((2 : ℝ) * (i + 1) - parityIndicator r₁) * Real.pi / m) +
      Real.cos ((2 : ℝ) * (j + 1) * Real.pi / n)|

def claim_1 : Prop :=
  ∀ (m n r₁ r₂ : ℕ),
    0 ≤ r₁ → r₁ ≤ m → 0 ≤ r₂ → r₂ ≤ n - 1 →
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      cylindricalEigenvalue m n r₁ i j =
        2 * (Real.cos (((2 : ℝ) * i - parityIndicator r₁) * Real.pi / m) +
          Real.cos ((2 : ℝ) * j * Real.pi / (n + 1)))) ∧
    cylindricalEnergy m n r₁ =
      2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        |Real.cos (((2 : ℝ) * (i + 1) - parityIndicator r₁) * Real.pi / m) +
          Real.cos ((2 : ℝ) * (j + 1) * Real.pi / (n + 1))| ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      cylindricalLaplacianEigenvalue m n r₁ i j =
        2 * (2 -
          Real.cos (((2 : ℝ) * i - parityIndicator r₁) * Real.pi / m) +
          Real.cos ((2 : ℝ) * j * Real.pi / n))) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      cylindricalLaplacianEigenvalue m n r₁ i j > 0 ∨
        (i = m ∧ j = n ∧ r₁ % 2 = 0 ∧
          cylindricalLaplacianEigenvalue m n r₁ i j = 0)) ∧
    cylindricalLaplacianEnergy m n r₁ =
      2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        |1 - 1 / (n : ℝ) -
          Real.cos (((2 : ℝ) * (i + 1) - parityIndicator r₁) * Real.pi / m) +
          Real.cos ((2 : ℝ) * (j + 1) * Real.pi / n)|

end Audit.A3636s27
