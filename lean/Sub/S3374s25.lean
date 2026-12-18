import Audit.A3374
import Audit.A3374s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s25

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3374.claim_25 ↔ Audit.A3374s25.claim_1 := by
  unfold Audit.A3374.claim_25 Audit.A3374s25.claim_1
  dsimp only
  constructor
  · intro h m n r s A B ha hb
    exact h m n r s A B ha hb
  · intro h m n r s A B ha hb
    exact h m n r s A B ha hb

end Sub.S3374s25
