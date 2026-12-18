import Audit.A3374
import Audit.A3374s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s37

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3374.claim_37 ↔ Audit.A3374s37.claim_1 := by
  unfold Audit.A3374.claim_37 Audit.A3374s37.claim_1
  constructor
  · intro h n hn E _ _ H hH
    obtain ⟨hA,hL,hE,hLE⟩ := h n hn E H hH
    exact ⟨hA,hL,hE.trans hLE,hLE⟩
  · intro h n hn E _ _ H hH
    obtain ⟨hA,hL,hE,hLE⟩ := h n hn E H hH
    exact ⟨hA,hL,hE.trans hLE.symm,hLE⟩

end Sub.S3374s37
