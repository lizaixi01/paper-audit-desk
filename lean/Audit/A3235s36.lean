import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s36

noncomputable def risingFactorial (z : ℝ) (n : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.range n, (z + ℓ)

noncomputable def gammaFun (z : ℝ) : ℝ :=
  Real.Gamma z

noncomputable def multivariateBeta (m : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∏ i ∈ Finset.range m, gammaFun (a (i + 1))) /
    gammaFun (∑ i ∈ Finset.range m, a (i + 1))

noncomputable def fRatio (m n : ℕ) (lam : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (β : ℕ → ℝ)
    (rho t : ℝ) : ℝ :=
  ((∏ i ∈ Finset.range m, gammaFun (1 + α (i + 1) * t)) *
      ∏ j ∈ Finset.range n, gammaFun (1 + β (j + 1) * t)) /
    (∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
      gammaFun (1 + lam (i + 1) (j + 1) * t)) ^ rho

def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (β : ℕ → ℝ) (t : ℝ),
    0 < m → 0 < n → 0 < t →
    (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n, 0 < lam (i + 1) (j + 1)) →
    (∀ i ∈ Finset.range m, α (i + 1) = ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) →
    (∀ j ∈ Finset.range n, β (j + 1) = ∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) →
    fRatio m n lam α β 2 t =
      (1 / t ^ (2 * m * n - m - n)) *
        (∏ i ∈ Finset.range m,
          (∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) /
            ∏ j ∈ Finset.range n, lam (i + 1) (j + 1)) *
        (1 / ∏ i ∈ Finset.range m,
          multivariateBeta m (fun k => lam (i + 1) k * t)) *
        (∏ j ∈ Finset.range n,
          (∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) /
            ∏ i ∈ Finset.range m, lam (i + 1) (j + 1)) *
        (1 / ∏ j ∈ Finset.range n,
          multivariateBeta m (fun k => lam k (j + 1) * t))

end Audit.A3235s36
