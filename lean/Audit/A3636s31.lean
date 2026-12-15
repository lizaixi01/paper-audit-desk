import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s31

noncomputable def parity (r : ℕ) : ℝ := if Even r then 0 else 1

noncomputable def cylLineEigenvalue (m n r : ℕ) (i j : ℕ) : ℝ :=
  2 * (Real.cos ((2 * (i + 1 : ℝ) - parity r) * Real.pi / m) -
    Real.cos (2 * (j + 1 : ℝ) * Real.pi / n) - 1)

noncomputable def cylLineSpectrum (m n r : ℕ) : Multiset ℝ :=
  ((Finset.range m ×ˢ Finset.range n).val.map fun p =>
    cylLineEigenvalue m n r p.1 p.2) +
      Multiset.replicate (m * (n - 1)) 2

noncomputable def cylLineEnergy (m n r : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    |1 - Real.cos ((2 * (i + 1 : ℝ) - parity r) * Real.pi / m) +
      Real.cos (2 * (j + 1 : ℝ) * Real.pi / n)| +
    2 * (m * (n - 1) : ℕ)

noncomputable def claim_1 : Prop :=
  ∀ (m n r₁ r₂ : ℕ),
    0 < m → 2 ≤ n → r₁ ≤ m → r₂ ≤ n - 1 →
      cylLineSpectrum m n r₁ =
        ((Finset.range m ×ˢ Finset.range n).val.map fun p =>
          cylLineEigenvalue m n r₁ p.1 p.2) +
            Multiset.replicate (m * (n - 1)) 2 ∧
      (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
        cylLineEigenvalue m n r₁ i j < 2 ∨
        (cylLineEigenvalue m n r₁ i j = 2 ∧
          i + 1 = m ∧ j + 1 = n ∧ Even r₁)) ∧
      cylLineEnergy m n r₁ =
        2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          |1 - Real.cos ((2 * (i + 1 : ℝ) - parity r₁) * Real.pi / m) +
            Real.cos (2 * (j + 1 : ℝ) * Real.pi / n)| +
          2 * (m * (n - 1) : ℕ)

end Audit.A3636s31
