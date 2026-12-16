import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s32

noncomputable def multivariateBeta (m : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∏ j ∈ Finset.range m, Real.Gamma (a (j + 1))) /
    Real.Gamma (∑ j ∈ Finset.range m, a (j + 1))
def claim_1 : Prop :=
  ∀ (m n ell : ℕ) (lam : ℕ → ℕ → ℝ) (theta y : ℕ → ℝ),
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
    (∀ k ∈ Finset.Icc 1 ell, 0 < theta k ∧ theta k < 1) →
    (∑ k ∈ Finset.Icc 1 ell, theta k) = 1 →
    (∀ k ∈ Finset.Icc 1 ell, 0 < y k) →
    ((∏ i ∈ Finset.Icc 1 m,
        multivariateBeta m (fun t => lam i t * (∑ k ∈ Finset.Icc 1 ell, theta k * y k))) /
      (∏ k ∈ Finset.Icc 1 ell,
        (∏ i ∈ Finset.Icc 1 m,
          multivariateBeta m (fun t => lam i t * y k)) ^ theta k)) *
      ((∏ j ∈ Finset.Icc 1 n,
        multivariateBeta m (fun t => lam t j * (∑ k ∈ Finset.Icc 1 ell, theta k * y k))) /
      (∏ k ∈ Finset.Icc 1 ell,
        (∏ j ∈ Finset.Icc 1 n,
          multivariateBeta m (fun t => lam t j * y k)) ^ theta k)) ≥
    ((∏ k ∈ Finset.Icc 1 ell,
        y k ^ ((2 * (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) * theta k)) /
      (∑ k ∈ Finset.Icc 1 ell,
        (theta k * y k) ^ (2 * (m : ℤ) * (n : ℤ) - (m : ℤ) - (n : ℤ)))) *
      (∏ i ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 n, lam i j) / (∏ j ∈ Finset.Icc 1 n, lam i j)) *
      (∏ j ∈ Finset.Icc 1 n,
        (∑ i ∈ Finset.Icc 1 m, lam i j) / (∏ i ∈ Finset.Icc 1 m, lam i j)) *
      (∏ k ∈ Finset.Icc 1 ell,
        ((∏ i ∈ Finset.Icc 1 m,
          (∏ j ∈ Finset.Icc 1 n, lam i j) / (∑ j ∈ Finset.Icc 1 n, lam i j)) *
        (∏ j ∈ Finset.Icc 1 n,
          (∏ i ∈ Finset.Icc 1 m, lam i j) / (∑ i ∈ Finset.Icc 1 m, lam i j))) ^ theta k)

end Audit.A3235s32
