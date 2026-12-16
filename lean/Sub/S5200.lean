import Mathlib
import Audit.A5169
import Audit.A5169s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5200

open Audit.A5169 Audit.A5169s10

theorem solution : Audit.A5169.claim_10 ↔ Audit.A5169s10.claim_1 := by
  constructor
  · intro h L _ _ a f hi hm x y xy hxy hya hx
    exact not_or.mp (h L f x y a hi hm xy hxy hya (not_or.mpr hx))
  · intro h L _ _ f x y a hi hm xy hxy hya hx
    exact not_or.mpr (h L a f hi hm x y xy hxy hya (not_or.mp hx))

end Sub.S5200
