import Mathlib
import Audit.A1504

set_option autoImplicit false

namespace Sub.S1676

theorem solution : Audit.A1504.claim_1 := by
  intro K _ t x1 x2 x3 x4 ht
  field_simp [ht]

end Sub.S1676
