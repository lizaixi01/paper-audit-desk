import Audit.A3111
import Audit.A3111s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s17

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3111.claim_17 ↔ Audit.A3111s17.claim_1 := by
  unfold Audit.A3111.claim_17 Audit.A3111s17.claim_1
  dsimp only
  constructor
  · intro h n m hn N hs hc x hx
    obtain ⟨h1,h2,h3,h4⟩ := h n m hn N hs hc x hx
    exact ⟨h2,h3,h4,h1⟩
  · intro h n m hn N hs hc x hx
    obtain ⟨h2,h3,h4,h1⟩ := h n m hn N hs hc x hx
    exact ⟨h1,h2,h3,h4⟩

end Sub.S3111s17
