import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s11

def claim_1 : Prop :=
  ∀ (ε : ℝ) (k : ℕ),
    (2 * min (1 + 2 * (14 * ε) ^ (1 / 3 : ℝ)) (4 * (harmonic k : ℝ))) =
      2 * min (1 + 2 * (14 * ε) ^ (1 / 3 : ℝ)) (2 * (harmonic k : ℝ))

end Audit.A3492s11
