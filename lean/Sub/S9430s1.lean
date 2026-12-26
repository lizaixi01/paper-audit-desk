import Mathlib
import Audit.A9430
import Audit.A9430s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9430s1

theorem solution : Audit.A9430.claim_1 ↔ Audit.A9430s1.claim_1 := by
  constructor
  · intro h D d p U V A δ hU hV hδ h1 hA
    exact h D d p A U V δ hU hV hδ h1 hA
  · intro h D d p A U V δ hU hV hδ h1 hA
    exact h D d p U V A δ hU hV hδ h1 hA

end Sub.S9430s1
