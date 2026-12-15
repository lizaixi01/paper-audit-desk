import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3735s6

open Finset Real

-- Theorem 3.6: the underbrace condition
-- (J(π*, M̂) - J(π̂_β, M̂)) ≥ α·(1/(1-γ))·E_{s~d^{π*}_M̂}[D_CQL(π*, π̂_β)(s)]
def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (J : (S → A → ℝ) → ℝ)
    (d : (S → A → ℝ) → S → ℝ)
    (D_CQL : (S → A → ℝ) → (S → A → ℝ) → S → ℝ)
    (pi_star : S → A → ℝ)
    (pi_hat_beta : S → A → ℝ)
    (α γ : ℝ)
    (h_gamma : 0 < γ ∧ γ < 1)
    (h_alpha : 0 ≤ α)
    (h_sum_d : ∑ s, d pi_star s = 1)
    (h_d_nonneg : ∀ s, 0 ≤ d pi_star s)
    (h_D_CQL_nonneg : ∀ s, 0 ≤ D_CQL pi_star pi_hat_beta s),
    (J pi_star - J pi_hat_beta) ≥
    α * (1 / (1 - γ)) * ∑ s, d pi_star s * D_CQL pi_star pi_hat_beta s

end Audit.A3735s6
