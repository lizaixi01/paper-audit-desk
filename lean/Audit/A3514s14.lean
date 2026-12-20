import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s14

open scoped BigOperators

def claim_1 : Prop :=
  ∀ p β : ℝ, 0 < p → p ≤ 1 → 0 < β → p^β * Real.log (1/p) ≤ (Real.exp 1 * β)⁻¹

end Audit.A3514s14
