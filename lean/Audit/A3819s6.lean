import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s6

noncomputable def D_CQL_def {S : Type*} [Fintype S] {A : Type*} [Fintype A]
    (pi : S → A → ℝ) (pi_hat : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, pi s a * (pi s a / pi_hat s a - 1)

noncomputable def claim_1 : Prop :=
  ∀ (S : Type*) [Fintype S] (A : Type*) [Fintype A]
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (R_max : ℝ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (pi_hat_beta : S → A → ℝ)
    (hpihb_dist : ∀ s, ∑ a, pi_hat_beta s a = 1)
    (hpihb_pos : ∀ s a, 0 < pi_hat_beta s a)
    (pi_star : S → A → ℝ)
    (hpi_star_dist : ∀ s, ∑ a, pi_star s a = 1)
    (hpi_star_pos : ∀ s a, 0 ≤ pi_star s a)
    (d_pi_star_Mhat : S → ℝ)
    (hd_dist : ∑ s, d_pi_star_Mhat s = 1)
    (D_count : S → ℝ)
    (hDcount_pos : ∀ s, 0 < D_count s)
    (C_r_delta C_T_delta : ℝ)
    (alpha : ℝ) (halpha : 0 < alpha)
    (J_pi_star_M J_pi_hat_beta_M J_pi_star_Mhat J_pi_hat_beta_Mhat : ℝ)
    (h_opt : J_pi_star_Mhat - J_pi_hat_beta_Mhat ≥
      alpha / (1 - γ) * ∑ s, d_pi_star_Mhat s * D_CQL_def pi_star pi_hat_beta s),
    J_pi_star_M ≥ J_pi_hat_beta_M -
      (2 * (C_r_delta / (1 - γ) + γ * R_max * C_T_delta / (1 - γ) ^ 2) *
        ∑ s, d_pi_star_Mhat s *
          (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (D_count s) *
            Real.sqrt (D_CQL_def pi_star pi_hat_beta s + 1)) -
        (J_pi_star_Mhat - J_pi_hat_beta_Mhat))

end Audit.A3819s6
