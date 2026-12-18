import Audit.A3140
import Audit.A3140s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s9

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_9 ↔ Audit.A3140s9.claim_1 := by
  unfold Audit.A3140.claim_9 Audit.A3140s9.claim_1
  dsimp only
  constructor
  · intro h F _ _ _ hc β hβ
    obtain ⟨⟨h1,h2,hd,h4⟩,⟨h5,h6,hd',h8⟩⟩ := h F hc β hβ
    exact ⟨⟨h1,h2,⟨hd.2,hd.1⟩,h4⟩,⟨h5,h6,⟨hd'.2,hd'.1⟩,h8⟩⟩
  · intro h F _ _ _ hc β hβ
    obtain ⟨⟨h1,h2,hd,h4⟩,⟨h5,h6,hd',h8⟩⟩ := h F hc β hβ
    exact ⟨⟨h1,h2,⟨hd.2,hd.1⟩,h4⟩,⟨h5,h6,⟨hd'.2,hd'.1⟩,h8⟩⟩

end Sub.S3140s9
