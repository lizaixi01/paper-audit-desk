import Mathlib
import Audit.A5039
import Audit.A5039s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5138

theorem solution : Audit.A5039.claim_12 ↔ Audit.A5039s12.claim_1 := by
  constructor
  · intro h a1 b1 a2 b2 ha1 hab1 hb1 ha2 hab2 hb2 hmin
    let u : Audit.A5039.Segment := ⟨⟨a1, ha1, le_trans hab1 hb1⟩, ⟨b1, le_trans ha1 hab1, hb1⟩, hab1⟩
    let v : Audit.A5039.Segment := ⟨⟨a2, ha2, le_trans hab2 hb2⟩, ⟨b2, le_trans ha2 hab2, hb2⟩, hab2⟩
    have hm : Audit.A5039.singletonSeg (Audit.A5039.segMeet u v) := Subtype.ext hmin
    rcases h u v hm with hu | hv
    · exact Or.inl (congrArg Subtype.val hu)
    · exact Or.inr (congrArg Subtype.val hv)
  · intro h u v hm
    have hmin : min u.lo.1 v.lo.1 = min u.hi.1 v.hi.1 := congrArg Subtype.val hm
    rcases h u.lo.1 u.hi.1 v.lo.1 v.hi.1 u.lo.2.1 u.ordered u.hi.2.2 v.lo.2.1 v.ordered v.hi.2.2 hmin with hu | hv
    · exact Or.inl (Subtype.ext hu)
    · exact Or.inr (Subtype.ext hv)

end Sub.S5138
