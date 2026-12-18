import Audit.A3034
import Audit.A3034s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3034s30

open Complex MeasureTheory Set
open scoped Topology Real

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3034.claim_30 ↔ Audit.A3034s30.claim_1 := by
  unfold Audit.A3034.claim_30 Audit.A3034s30.claim_1
  constructor
  · intro h a r R s ha hs hr
    obtain ⟨hint,he⟩ := h a ha s hs r R hr.1 hr.2.1 hr.2.2
    exact ⟨he.symm,hint⟩
  · intro h a ha s hs r R hr h1 hR
    obtain ⟨he,hint⟩ := h a r R s ha hs ⟨hr,h1,hR⟩
    exact ⟨hint,he.symm⟩

end Sub.S3034s30
