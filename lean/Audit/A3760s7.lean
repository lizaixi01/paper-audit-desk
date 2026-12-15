import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3760s7

def claim_1 : Prop :=
  ∀ (S : Type) [Fintype S] (A : Type) [Fintype A]
    (transition : S → A → S → ℝ)
    (reward : S → A → ℝ)
    (discount : ℝ)
    (hγ_pos : 0 < discount)
    (hγ_lt1 : discount < 1)
    (dataset : List (S × A × ℝ × S))
    (Rmax : ℝ)
    (hRmax_pos : 0 < Rmax)
    (hr_bound : ∀ s a, |reward s a| ≤ Rmax)
    (hat_behavior : S → A → ℝ)
    (hhat_behavior_valid : ∀ s, ∑ a, hat_behavior s a = 1)
    (hhat_behavior_nn : ∀ s a, 0 ≤ hat_behavior s a)
    (pi_star : S → A → ℝ)
    (hpi_star_valid : ∀ s, ∑ a, pi_star s a = 1)
    (hpi_star_nn : ∀ s a, 0 ≤ pi_star s a)
    (Cr_delta : ℝ)
    (CT_delta : ℝ)
    (alpha : ℝ)
    (halpha_nn : 0 ≤ alpha)
    (state_count : S → ℝ)
    (hstate_count_pos : ∀ s, 0 < state_count s)
    (d_pi_star_hatM : S → ℝ)
    (hd_nonneg : ∀ s, 0 ≤ d_pi_star_hatM s)
    (hd_sum : ∑ s, d_pi_star_hatM s = 1)
    (J : (S → A → ℝ) → ℝ),
    J pi_star ≥ J hat_behavior
      - 2 * (Cr_delta / (1 - discount) + discount * Rmax * CT_delta / ((1 - discount) ^ 2))
        * (∑ s, d_pi_star_hatM s * (Real.sqrt ((Fintype.card A : ℝ) / state_count s)
            * Real.sqrt ((∑ a, pi_star s a * (pi_star s a / hat_behavior s a - 1)) + 1)))
      + alpha * (1 / (1 - discount))
        * (∑ s, d_pi_star_hatM s * (∑ a, pi_star s a * (pi_star s a / hat_behavior s a - 1)))

end Audit.A3760s7
