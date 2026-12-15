import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s31

noncomputable def paperParity (r : ℕ) : ℕ := r % 2

noncomputable def cylindricalAdjacencyEigenvalue (m n i j : ℕ) (r₁ : ℕ) : ℝ :=
  2 * (Real.cos (((2 * (i + 1 : ℕ) : ℝ) - (paperParity r₁ : ℝ)) * Real.pi / (m : ℝ)) -
    Real.cos ((2 * (j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) - 1)

noncomputable def cylindricalLineEigenvalues (m n : ℕ) (r₁ : ℕ) : Multiset ℝ :=
  (Multiset.bind (Multiset.range m) (fun i =>
    (Multiset.range n).map (fun j =>
      cylindricalAdjacencyEigenvalue m n i j r₁))) +
  Multiset.replicate (m * (n - 1)) 2

noncomputable def cylindricalLineEnergy (m n : ℕ) (r₁ : ℕ) : ℝ :=
  2 * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    |1 - Real.cos (((2 * (i + 1 : ℕ) : ℝ) - (paperParity r₁ : ℝ)) *
      Real.pi / (m : ℝ)) +
      Real.cos ((2 * (j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))|) +
  2 * (m : ℝ) * ((n - 1 : ℕ) : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (m n r₁ r₂ : ℕ),
    0 < m → 2 ≤ n → r₁ ≤ m → r₂ ≤ n - 1 →
    let values : Multiset ℝ := cylindricalLineEigenvalues m n r₁
    (∀ x ∈ values, x ≤ 2) ∧
    ((∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
        cylindricalAdjacencyEigenvalue m n i j r₁ < 2) ∨
      (paperParity r₁ = 0 ∧
        cylindricalAdjacencyEigenvalue m n (m - 1) (n - 1) r₁ = 2 ∧
        (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
          (i = m - 1 ∧ j = n - 1) ∨
          cylindricalAdjacencyEigenvalue m n i j r₁ < 2))) ∧
    ((values.filter (fun x => x = 2)).card =
      (if paperParity r₁ = 0 then 1 else 0) + m * (n - 1)) ∧
    cylindricalLineEnergy m n r₁ =
      (values.map (fun x => |x|)).sum

end Audit.A3636s31
