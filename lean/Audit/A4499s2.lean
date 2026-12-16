import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4499s2

def claim_1 : Prop :=
  ∀ r : ℕ, 0 < r →
    let L : ℝ := (harmonic (r - 1) : ℝ) - Real.log r
    1 / (2 * (r : ℝ)) < Real.eulerMascheroniConstant - L ∧
      Real.eulerMascheroniConstant - L < ((r : ℝ) + 2) / (2 * (r : ℝ) * (r + 1))

end Audit.A4499s2
