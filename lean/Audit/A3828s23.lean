import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s23

def claim_1 : Prop :=
  ∀ S N k C_E : ℝ,
    0 ≤ S → 0 < N → 0 < k → k ≤ 1 →
    Real.log (1 + S / (N / k ^ 2 + 1)) ≤ C_E ∧
      C_E ≤ Real.log (1 + k ^ 2 * (S + 1) / (N - 1))

end Audit.A3828s23
