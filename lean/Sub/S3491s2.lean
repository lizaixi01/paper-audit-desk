import Mathlib
import Audit.A3491
import Audit.A3491s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3491.claim_2 ↔ Audit.A3491s2.claim_1 := by
  constructor
  · intro h G hG hFin hD ε η he hε heta hη B f w hw m hm
    have hh : hD = Audit.A3491.dualFintype G := Subsingleton.elim _ _
    subst hD
    exact h G ε η he hε heta hη B f w hw m hm
  · intro h G hG hFin ε η he hε heta hη B f w hw m hm
    exact @h G hG hFin (Audit.A3491.dualFintype G) ε η he hε heta hη B f w hw m hm

end Sub.S3491s2
