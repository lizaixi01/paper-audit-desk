import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s25

def claim_1 : Prop :=
  ∀ (d N K : ℕ) (hN : 0 < N) (hK : 0 < K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fi : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_fi : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fstar beta delta sigma mu eta : ℝ)
    (hbeta : 0 ≤ beta) (hmu : 0 ≤ mu) (hsigma : 0 ≤ sigma) (hdelta : 0 ≤ delta)
    (hf_smooth : ∀ x y, ‖grad_f x - grad_f y‖ ≤ beta * ‖x - y‖)
    (hfi_smooth : ∀ i x y, ‖grad_fi i x - grad_fi i y‖ ≤ beta * ‖x - y‖)
    (hbhd : ∀ i x y, ‖(grad_fi i x - grad_fi i y) - (grad_f x - grad_f y)‖ ≤ delta * ‖x - y‖)
    (hvar : ∀ i x, ∃ g : EuclideanSpace ℝ (Fin d), ‖g - grad_fi i x‖ ^ 2 ≤ sigma ^ 2)
    (hquad_f : ∃ (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (xs : EuclideanSpace ℝ (Fin d)), (∀ x, grad_f x = A x - A xs) ∧ f xs = fstar)
    (hquad_fi : ∀ i, ∃ (Ai : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (xi : EuclideanSpace ℝ (Fin d)), ∀ x, grad_fi i x = Ai x - Ai xi)
    (heta : eta ≤ 1 / (10 * beta) ∧ (delta = 0 ∨ eta ≤ 1 / (21 * delta * (K : ℝ))) ∧ (mu = 0 ∨ eta ≤ 1 / (10 * mu * (K : ℝ))))
    (eg : ℕ → ℝ) (heg : ∀ k, 0 ≤ eg k)
    (x_prev x_curr : EuclideanSpace ℝ (Fin d))
    (hmu_case : mu = 0 ∨ 0 < mu),
    (eta / 6) * (∑ k ∈ Finset.Icc 1 K, ((1 - mu * eta / 6) ^ (1 - (k : ℤ))) * eg k) ≤ (f x_prev - fstar) - ((1 - mu * eta / 6) ^ (1 - (K : ℤ))) * (f x_curr - fstar) + ∑ k ∈ Finset.Icc 1 K, ((1 - mu * eta / 6) ^ (1 - (k : ℤ))) * 8 * eta * sigma ^ 2 / (N : ℝ)

end Audit.A3673s25
