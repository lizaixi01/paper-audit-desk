import Audit.A3269
import Audit.A3269s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3269s48

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3269.claim_48 ↔ Audit.A3269s48.claim_1 := by
  unfold Audit.A3269.claim_48 Audit.A3269s48.claim_1
  constructor
  · intro h F hf hd ht p hp hq k b hk hk'
    have hb := h F p hq k b hk hk'
    exact sub_le_iff_le_add.mp hb
  · intro h F hf hd ht p hp hq k b hk hk'
    have hb := h F p hq k b hk hk'
    exact sub_le_iff_le_add.mpr hb

end Sub.S3269s48
