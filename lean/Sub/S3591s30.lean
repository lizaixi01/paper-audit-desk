import Audit.A3591
import Audit.A3591s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s30

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3591.claim_30 ↔ Audit.A3591s30.claim_1 := by
  unfold Audit.A3591.claim_30 Audit.A3591s30.claim_1
  dsimp only
  constructor
  · intro h m n r s A B hm hn ha hb
    obtain ⟨h0,h1⟩ := h m n r s A B hm hn ha hb
    exact ⟨h0,fun E _ _ H hi => ⟨(h1 E H hi).2,(h1 E H hi).1⟩⟩
  · intro h m n r s A B hm hn ha hb
    obtain ⟨h0,h1⟩ := h m n r s A B hm hn ha hb
    exact ⟨h0,fun E _ _ H hi => ⟨(h1 E H hi).2,(h1 E H hi).1⟩⟩

end Sub.S3591s30
