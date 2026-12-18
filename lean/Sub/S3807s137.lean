import Audit.A3807
import Audit.A3807s137

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3807s137

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3807.claim_137 ↔ Audit.A3807s137.claim_1 := by
  unfold Audit.A3807.claim_137 Audit.A3807.qfrConstaReciprocal Audit.A3807s137.claim_1
  constructor
  · intro h n hn κ hκ g hg hd
    obtain ⟨t,ht⟩ := h n hn κ hκ g hg hd
    exact ⟨t, sub_eq_iff_eq_add.mp ht⟩
  · intro h n hn κ hκ g hg hd
    obtain ⟨t,ht⟩ := h n hn κ hκ g hg hd
    exact ⟨t, sub_eq_iff_eq_add.mpr ht⟩

end Sub.S3807s137
