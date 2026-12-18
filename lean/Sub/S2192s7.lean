import Audit.A2192
import Audit.A2192s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2192s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2192.claim_7 ↔ Audit.A2192s7.claim_1 := by
  unfold Audit.A2192.claim_7 Audit.A2192s7.claim_1
  constructor
  · intro h n d k T o α ha ht
    obtain ⟨h1,h2,h3⟩ := h n d k T o α ht ha.1 ha.2
    exact ⟨h3,h1,h2⟩
  · intro h n d k T o α ht ha hb
    obtain ⟨h3,h1,h2⟩ := h n d k T o α ⟨ha,hb⟩ ht
    exact ⟨h1,h2,h3⟩

end Sub.S2192s7
