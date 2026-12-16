import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s12

noncomputable def exp_r (x r : ℝ) : ℝ :=
  (1 + r * x) ^ (1 / r)

def claim_1 : Prop :=
  ∀ x r r' : ℝ,
    0 ≤ x ∧ x ≤ 1 ∧
    -1 ≤ r ∧ r < 0 ∧
    -1 ≤ r' ∧ r' < 0 ∧
    1 + r * x ≥ 0 ∧
    1 + r' * x ≥ 0 ∧
    r ≤ r' →
      exp_r x r ≥ exp_r x r'

end Audit.A3109s12
