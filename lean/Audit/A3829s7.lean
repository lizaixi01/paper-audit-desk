import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s7

def claim_1 : Prop :=
  ∀ (J_pi_star_M J_pi_beta_M : ℝ)
    (C_r_delta C_T_delta gamma R_max alpha : ℝ)
    (E_sqrt_D_CQL E_D_CQL : ℝ),
    0 < gamma → gamma < 1 →
    0 < R_max → 0 < alpha →
    0 < C_r_delta → 0 < C_T_delta →
    J_pi_star_M ≥ J_pi_beta_M - (2 * (C_r_delta / (1 - gamma) + gamma * R_max * C_T_delta / (1 - gamma) ^ 2) * E_sqrt_D_CQL) + alpha / (1 - gamma) * E_D_CQL

end Audit.A3829s7
