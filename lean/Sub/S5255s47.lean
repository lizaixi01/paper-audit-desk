import Audit.A5255
import Audit.A5255s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5255s47

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5255.claim_47 ↔ Audit.A5255s47.claim_1 := by
  unfold Audit.A5255.claim_47 Audit.A5255s47.claim_1
  constructor
  · intro h n hn x hx
    rcases h n hn ⟨x,hx⟩ with hzero | hr
    · exact Or.inl (congrArg Subtype.val hzero)
    · exact Or.inr hr
  · intro h n hn x
    rcases h n hn x.val x.property with hzero | hr
    · exact Or.inl (Subtype.ext hzero)
    · exact Or.inr hr

end Sub.S5255s47
