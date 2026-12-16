import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s35

noncomputable def multinomialCoeff (s : ℝ) (k : ℕ) (a : ℕ → ℝ) : ℝ :=
  Real.Gamma (1 + s) / ∏ j ∈ Finset.Icc 1 k, Real.Gamma (1 + a j)

noncomputable def gammaRatio (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alpha beta : ℕ → ℝ) (rho t : ℝ) : ℝ :=
  ((∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + alpha i * t)) * (∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + beta j * t))) / ((∏ i ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) ^ rho)

def claim_1 : Prop :=
  ∀ m n : ℕ, ∀ lam : ℕ → ℕ → ℝ, ∀ alpha beta : ℕ → ℝ, ∀ t : ℝ,
    0 < t →
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
    (∀ i ∈ Finset.Icc 1 m, alpha i = ∑ j ∈ Finset.Icc 1 n, lam i j) →
    (∀ j ∈ Finset.Icc 1 n, beta j = ∑ i ∈ Finset.Icc 1 m, lam i j) →
    gammaRatio m n lam alpha beta 2 t =
      ((∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + (∑ j ∈ Finset.Icc 1 n, lam i j) * t) / ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) * (∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + (∑ i ∈ Finset.Icc 1 m, lam i j) * t) / ∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + lam i j * t))) ∧
      ((∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + (∑ j ∈ Finset.Icc 1 n, lam i j) * t) / ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) * (∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + (∑ i ∈ Finset.Icc 1 m, lam i j) * t) / ∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + lam i j * t))) =
      ((∏ i ∈ Finset.Icc 1 m, multinomialCoeff (∑ j ∈ Finset.Icc 1 n, lam i j * t) m (fun j => lam i j * t)) * (∏ j ∈ Finset.Icc 1 n, multinomialCoeff (∑ i ∈ Finset.Icc 1 m, lam i j * t) m (fun i => lam i j * t)))

end Audit.A3235s35
