import Audit.A3636
import Audit.A3636s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s32

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_32 ↔ Audit.A3636s32.claim_1 := by
  unfold Audit.A3636.claim_32 Audit.A3636s32.claim_1
  dsimp only
  constructor
  · intro h m n r s A B ha hb
    obtain ⟨hc,hv⟩ := h m n r s A B ha hb
    refine ⟨hc,?_⟩
    intro E _ _ H hH
    obtain ⟨h1,h2,h3,h4⟩ := hv E H hH
    exact ⟨h2,h1,h4,h3⟩
  · intro h m n r s A B ha hb
    obtain ⟨hc,hv⟩ := h m n r s A B ha hb
    refine ⟨hc,?_⟩
    intro E _ _ H hH
    obtain ⟨h2,h1,h4,h3⟩ := hv E H hH
    exact ⟨h1,h2,h3,h4⟩

end Sub.S3636s32
