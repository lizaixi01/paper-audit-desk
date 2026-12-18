import Audit.A2887
import Audit.A2887s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2887s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2887.claim_6 ↔ Audit.A2887s6.claim_1 := by
  unfold Audit.A2887.claim_6 Audit.A2887s6.claim_1
  constructor
  · intro h d n P hd a b
    exact (h d n hd ⟨P.length,P.monotone_rows,P.total_boxes⟩ a b).symm
  · intro h d n hd P a b
    exact (h d n ⟨P.rows,P.antitone,P.sum_eq⟩ hd a b).symm

end Sub.S2887s6
