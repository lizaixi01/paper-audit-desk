import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4298s23

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (2 / Real.pi) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x| * Real.sqrt (1 - x^2) = 4 / (3 * Real.pi)

end Audit.A4298s23
