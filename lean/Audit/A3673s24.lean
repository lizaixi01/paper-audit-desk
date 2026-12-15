import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s24

def claim_1 : Prop :=
  ∀ (d N K : ℕ) (mu beta delta sigma eta : ℝ)
    (y : ℕ → ℕ → (Fin d → ℝ))
    (xi tildeXi : ℕ → ℝ)
    (Egrad EgradMean : ℕ → ℝ)
    (hessianSimilarity : Prop)
    (smoothness : Prop)
    (variance : Prop)
    (quadratic : Prop)
    (nonconvexOrGeneralConvex : Prop),
    hessianSimilarity →
    smoothness →
    variance →
    quadratic →
    eta ≤ min (1 / (10 * beta)) (min (1 / (22 * delta * K)) (1 / (mu * K))) →
    nonconvexOrGeneralConvex →
    (∀ k : ℕ,
      xi k ≤ (1 - mu * eta / 6) * tildeXi k -
        (eta / 6) * EgradMean k + 7 * beta * eta ^ 2 * sigma ^ 2) →
    (∀ k : ℕ,
      tildeXi k ≤ (1 - mu * eta / 6) * tildeXi (k - 1) -
        (eta / 6) * EgradMean k) →
    (∀ k : ℕ,
      xi k ≤ (1 - mu * eta / 6) * xi (k - 1) -
        (eta / 6) * Egrad k + 7 * beta * eta ^ 2 * sigma ^ 2) →
    (∀ k : ℕ,
      tildeXi k ≤ (1 - mu * eta / 6) * tildeXi (k - 1) -
        (eta / 6) * EgradMean k) →
    (∀ k : ℕ, y k 0 = y (k - 1) 0)

end Audit.A3673s24
