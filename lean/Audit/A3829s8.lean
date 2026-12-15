import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s8

def claim_1 : Prop :=
  ∀ (S : Type) (A : Type) (hS : Fintype S) (hA : Fintype A),
  ∀ (absJ : ℝ) (C_r_delta : ℝ) (C_T_delta : ℝ) (R_max : ℝ) (gamma : ℝ)
  (d_pi : S → ℝ) (D_count : S → ℝ) (D_CQL_val : S → ℝ)
  (h1 : 1 - gamma ≠ 0) (h2 : ∀ s : S, D_count s ≠ 0) (h3 : ∀ s : S, D_CQL_val s + 1 ≥ 0),
  absJ ≤ (C_r_delta / (1 - gamma) + gamma * R_max * C_T_delta / (1 - gamma) ^ 2) *
    ∑ s : S, d_pi s * (Real.sqrt (Fintype.card A) / D_count s) * Real.sqrt (D_CQL_val s + 1)

end Audit.A3829s8
