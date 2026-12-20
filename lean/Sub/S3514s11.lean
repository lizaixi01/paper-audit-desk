import Mathlib
import Audit.A3514
import Audit.A3514s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s11

open scoped BigOperators

theorem solution : Audit.A3514.claim_11 ↔ Audit.A3514s11.claim_1 := by
  unfold Audit.A3514.claim_11 Audit.A3514s11.claim_1
  constructor
  · intro h ρ δ α x hρ hρ1 hδ hδ1 hx hineq
    exact h ρ δ x α hδ hδ1 hρ hρ1 hx hineq
  · intro h ρ δ x α hδ hδ1 hρ hρ1 hx hineq
    exact h ρ δ α x hρ hρ1 hδ hδ1 hx hineq

end Sub.S3514s11
