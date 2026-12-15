import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s6

open Finset Real

-- Theorem 3.6: the explicit definition of ζ as printed in the paper
def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (J : (S → A → ℝ) → ℝ)
    (d : (S → A → ℝ) → S → ℝ)
    (D_CQL : (S → A → ℝ) → (S → A → ℝ) → S → ℝ)
    (pi_star : S → A → ℝ)
    (pi_hat_beta : S → A → ℝ)
    (C_r_delta C_T_delta Rmax γ : ℝ)
    (h_gamma : 0 < γ ∧ γ < 1)
    (card_A : ℕ := Fintype.card A)
    (D_count : S → ℝ)
    (hD_pos : ∀ s, 0 < D_count s)
    (h_sum_d : ∑ s, d pi_star s = 1)
    (h_d_nonneg : ∀ s, 0 ≤ d pi_star s)
    (h_D_CQL_nonneg : ∀ s, 0 ≤ D_CQL pi_star pi_hat_beta s + 1),
    ∃ zeta : ℝ,
      zeta =
        2 * (C_r_delta / (1 - γ) + γ * Rmax * C_T_delta / (1 - γ)^2) *
        ∑ s, d pi_star s *
          (Real.sqrt (card_A : ℝ) / Real.sqrt (D_count s)) *
          Real.sqrt (D_CQL pi_star pi_hat_beta s + 1) -
        (J pi_star - J pi_hat_beta) ∧
      zeta ≥
        2 * (C_r_delta / (1 - γ) + γ * Rmax * C_T_delta / (1 - γ)^2) *
        ∑ s, d pi_star s *
          (Real.sqrt (card_A : ℝ) / Real.sqrt (D_count s)) *
          Real.sqrt (D_CQL pi_star pi_hat_beta s + 1) -
        (1 / (1 - γ)) *
        ∑ s, d pi_star s * D_CQL pi_star pi_hat_beta s

end Audit.A3751s6
