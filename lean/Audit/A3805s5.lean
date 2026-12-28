import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s5

def claim_1 : Prop :=
  ∀ (x lam : ℝ), 0 < x → 0 < lam →
    (x * lam * (2 + 3 * x * lam - x ^ 2 * lam)) /
        (2 * (x * lam + 1) ^ 2) <
      Real.log (x * lam + 1)

end Audit.A3805s5
