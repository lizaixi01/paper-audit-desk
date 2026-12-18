import Mathlib
import Audit.A2739
import Audit.A2739s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2739.claim_2 ↔ Audit.A2739s2.claim_1 := by
  unfold Audit.A2739.claim_2 Audit.A2739s2.claim_1 Audit.A2739.auditPrinted Audit.A2739.auditGap Audit.A2739.auditInner
  constructor
  · intro h K E k e i a A x y
    exact h K E a A x y
  · intro h K k E e i a A x y
    exact h (𝕜:=K) (H:=E) a A x y

end Sub.S2739s2
