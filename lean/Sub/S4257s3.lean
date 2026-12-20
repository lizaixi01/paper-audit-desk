import Mathlib
import Audit.A4257
import Audit.A4257s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4257s3

theorem solution : Audit.A4257.claim_3 ↔ Audit.A4257s3.claim_1 := by
  unfold Audit.A4257.claim_3 Audit.A4257s3.claim_1
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · intro E ν h
      obtain ⟨K,hc,hs,hd⟩ := ha E ν h
      exact ⟨K,hs,hc,hd⟩
    · intro E ν hc h
      exact hb E hc ν h
  · rintro ⟨ha,hb⟩
    constructor
    · intro E ν h
      obtain ⟨K,hs,hc,hd⟩ := ha E ν h
      exact ⟨K,hc,hs,hd⟩
    · intro E hc ν h
      exact hb E ν hc h

end Sub.S4257s3
