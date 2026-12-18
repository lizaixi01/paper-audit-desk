import Audit.A3236
import Audit.A3236s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3236s3

open CategoryTheory CategoryTheory.MonoidalCategory

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3236.claim_3 ↔ Audit.A3236s3.claim_1 := by
  unfold Audit.A3236.claim_3 Audit.A3236s3.claim_1 Audit.A3236s3.hasRightDual
  constructor
  · intro h C c ab lc mon pre lin M D pairing
    obtain ⟨hp,hi⟩ := h C M D ⟨pairing⟩
    exact ⟨hp, fun hD I hI => hi I hI hD⟩
  · intro h C c ab lc mon pre lin M D hMD
    obtain ⟨pairing⟩ := hMD
    letI : ExactPairing M D := pairing
    obtain ⟨hp,hi⟩ := h C M D
    exact ⟨hp, fun I hI hD => hi hD I hI⟩

end Sub.S3236s3
