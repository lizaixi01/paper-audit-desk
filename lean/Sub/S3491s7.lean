import Mathlib
import Audit.A3491
import Audit.A3491s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3491.claim_7 ↔ Audit.A3491s7.claim_1 := by
  constructor
  · intro h G hG hFin hD B B' A hb hb' ha hsub f hf hnonzero ν hν
    have hh : hD = Audit.A3491.dualFintype G := Subsingleton.elim _ _
    subst hD
    exact h G B B' A hb hb' ha hsub f hf hnonzero ν hν
  · intro h G hG hFin B B' A hb hb' ha hsub f hf hnonzero ν hν
    exact @h G hG hFin (Audit.A3491.dualFintype G) B B' A hb hb' ha hsub f hf hnonzero ν hν

end Sub.S3491s7
