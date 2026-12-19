import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6753s10

set_option maxHeartbeats 100000 in
def claim_1 : Prop := ∀ φ : ℝ, (1 + Real.cos φ) ^ 2 = 3 / 2 + 2 * Real.cos φ + Real.cos (2 * φ)

end Audit.A6753s10
