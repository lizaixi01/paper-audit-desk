import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2004s1

def claim_1 : Prop :=
  ∀ N : ℕ, 1 < N →
    (N : ℝ) - 1 ≤ 96 * 320 * 35 * 10 ^ 96 * Real.log (200 * 35 * 10) →
    (N : ℝ) < 10 ^ 103

end Audit.A2004s1
