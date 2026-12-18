import Audit.A3636
import Audit.A3636s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s25

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_25 ↔ Audit.A3636s25.claim_1 := by
  unfold Audit.A3636.claim_25 Audit.A3636s25.claim_1
  dsimp only
  constructor
  · intro h m n r s A B ha hb
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h m n r s A B ha hb
    exact ⟨h1,h2,h3,h4,h5,h6,h0⟩
  · intro h m n r s A B ha hb
    obtain ⟨h1,h2,h3,h4,h5,h6,h0⟩ := h m n r s A B ha hb
    exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

end Sub.S3636s25
