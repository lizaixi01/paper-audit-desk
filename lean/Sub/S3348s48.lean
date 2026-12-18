import Audit.A3348
import Audit.A3348s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s48

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3348.claim_48 ↔ Audit.A3348s48.claim_1 := by
  unfold Audit.A3348.claim_48 Audit.A3348s48.claim_1
  constructor
  · intro h F hf hd ht p hp hq k b hk hk'
    have hb := h F p hq k b hk hk'
    exact sub_le_iff_le_add.mp hb
  · intro h F hf hd ht p hp hq k b hk hk'
    have hb := h F p hq k b hk hk'
    exact sub_le_iff_le_add.mpr hb

end Sub.S3348s48
