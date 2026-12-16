import Mathlib
import Audit.A3319
import Audit.A3319s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s2

theorem solution : Audit.A3319.claim_2 ↔ Audit.A3319s2.claim_1 := by
  constructor
  · intro h X hg h4
    refine h X ?_ h4
    intro p hp q hq r hr hpq hpr hqr
    exact hg p hp q hq r hr hpq hqr hpr
  · intro h X hg h4
    refine h X ?_ h4
    intro a ha b hb c hc hab hac hbc
    exact hg a ha b hb c hc hab hbc hac

end Sub.S3319s2
