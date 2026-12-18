import Audit.A3636
import Audit.A3636s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s30

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_30 ↔ Audit.A3636s30.claim_1 := by
  unfold Audit.A3636.claim_30 Audit.A3636s30.claim_1
  dsimp only
  constructor
  · intro h m n r s A B hm hn ha hb
    obtain ⟨h0,h1⟩ := h m n r s A B hm hn ha hb
    exact ⟨h0,fun E _ _ H hi => ⟨(h1 E H hi).2,(h1 E H hi).1⟩⟩
  · intro h m n r s A B hm hn ha hb
    obtain ⟨h0,h1⟩ := h m n r s A B hm hn ha hb
    exact ⟨h0,fun E _ _ H hi => ⟨(h1 E H hi).2,(h1 E H hi).1⟩⟩

end Sub.S3636s30
