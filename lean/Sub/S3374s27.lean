import Audit.A3374
import Audit.A3374s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s27

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3374.claim_27 ↔ Audit.A3374s27.claim_1 := by
  unfold Audit.A3374.claim_27 Audit.A3374s27.claim_1
  dsimp only
  constructor
  · intro h m n r s A B ha hb
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h m n r s A B ha hb
    exact ⟨h1,h2,h3,h5,h4,h6⟩
  · intro h m n r s A B ha hb
    obtain ⟨h1,h2,h3,h5,h4,h6⟩ := h m n r s A B ha hb
    exact ⟨h1,h2,h3,h4,h5,h6⟩

end Sub.S3374s27
