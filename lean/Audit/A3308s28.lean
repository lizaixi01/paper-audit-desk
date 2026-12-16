import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s28

noncomputable def alphaRow (m n : ℕ) (lam : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, lam i j

noncomputable def betaCol (m n : ℕ) (lam : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, lam i j

noncomputable def stirlingQuotient (m n : ℕ) (lam : ℕ → ℕ → ℝ) (ρ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 m, (alphaRow m n lam i * t) ^ (alphaRow m n lam i * t + 1 / 2)) *
    (∏ j ∈ Finset.Icc 1 n, (betaCol m n lam j * t) ^ (betaCol m n lam j * t + 1 / 2)) /
    (∏ j ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n,
      (lam i j * t) ^ (lam i j * t + 1 / 2)) ^ ρ

noncomputable def stirlingExpression (m n : ℕ) (lam : ℕ → ℕ → ℝ) (ρ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ((m : ℝ) + (n : ℝ) - (m : ℝ) * (n : ℝ) * ρ) / 2 * Real.log (2 * Real.pi) +
    (Real.log (stirlingQuotient m n lam ρ i t) -
      (2 - ρ) * t * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n, lam i j)

def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (ρ : ℝ),
    1 ≤ m → 1 ≤ n →
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
    ρ < 2 →
    ∀ i ∈ Finset.Icc 1 m,
      Filter.Tendsto (stirlingExpression m n lam ρ i) Filter.atTop Filter.atTop

end Audit.A3308s28
