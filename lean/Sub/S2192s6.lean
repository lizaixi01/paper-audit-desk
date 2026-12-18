import Audit.A2192
import Audit.A2192s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2192s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2192.claim_6 ↔ Audit.A2192s6.claim_1 := by
  unfold Audit.A2192.claim_6 Audit.A2192s6.claim_1
  dsimp only
  constructor
  · intro h n k T root d α ht ha hb
    obtain ⟨h1,h2,h3⟩ := h n k T root d α ht ha hb
    exact ⟨h1,h3,h2⟩
  · intro h n k T root d α ht ha hb
    obtain ⟨h1,h3,h2⟩ := h n k T root d α ht ha hb
    exact ⟨h1,h2,h3⟩

end Sub.S2192s6
