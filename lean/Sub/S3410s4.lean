import Audit.A3410
import Audit.A3410s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3410s4

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3410.claim_4 ↔ Audit.A3410s4.claim_1 := by
  unfold Audit.A3410.claim_4 Audit.A3410s4.claim_1
  constructor
  · intro h d hd f F hC hInt
    exact (h d hd f F hInt hC.2 hC.1).symm
  · intro h d hd f F hInt hConj hAxis
    exact (h d hd f F ⟨hAxis,hConj⟩ hInt).symm

end Sub.S3410s4
