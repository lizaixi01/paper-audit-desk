import Audit.A3561
import Audit.A3561s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s11

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3561.claim_11 ↔ Audit.A3561s11.claim_1 := by
  unfold Audit.A3561.claim_11 Audit.A3561s11.claim_1
  constructor
  · intro h
    constructor
    · intro V _ _ K _ C P d hc hd hcrit
      let D : Audit.A3561.Clutter V := ⟨C,hc.1,hc.2⟩
      exact h.1 V K D P d hd hcrit
    · intro V _ _ K _ G _ P t hp ht
      exact (h.2 V K G P t hp ht).symm
  · intro h
    constructor
    · intro V _ _ K _ C P d hd hcrit
      exact h.1 V K C.edges P d ⟨C.nonempty_mem,C.antichain⟩ hd hcrit
    · intro V _ _ K _ G _ P t hp ht
      exact (h.2 V K G P t hp ht).symm

end Sub.S3561s11
