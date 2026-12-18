import Audit.A3636
import Audit.A3636s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s62

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_62 ↔ Audit.A3636s62.claim_1 := by
  unfold Audit.A3636.claim_62 Audit.A3636s62.claim_1
  constructor
  · intro h V E _ _ _ A H hinc hpos hline
    have hc := h V E A H hpos hinc hline
    exact ⟨hc.2,hc.1⟩
  · intro h V E _ _ _ A H hpos hinc hline
    have hc := h V E A H hinc hpos hline
    exact ⟨hc.2,hc.1⟩

end Sub.S3636s62
