import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3659s56

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  let d : ℝ := 1 / 5
  let rho : ℝ := 1 / 3
  let C_1 : ℝ :=
    2 * (1 + Real.sqrt rho) /
      (Real.sqrt (1 - d) - Real.sqrt rho * Real.sqrt (1 + d))
  ((12.04 - 1 / 200 : ℝ) ≤ C_1 ∧ C_1 < (12.04 + 1 / 200 : ℝ)) ∧
  ((8.77 - 1 / 200 : ℝ) ≤ C_1 ∧ C_1 < (8.77 + 1 / 200 : ℝ))

end Audit.A3659s56
