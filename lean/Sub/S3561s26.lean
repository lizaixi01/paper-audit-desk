import Audit.A3561
import Audit.A3561s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s26

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3561.claim_26 ↔ Audit.A3561s26.claim_1 := by
  unfold Audit.A3561.claim_26 Audit.A3561s26.claim_1
  dsimp only
  constructor
  · intro h V _ _ K _ C hc hminor
    let D : Audit.A3561.Clutter V := ⟨C,hc.1,hc.2⟩
    exact h V K D hminor
  · intro h V _ _ K _ C hminor
    exact h V K C.edges ⟨C.nonempty_mem,C.antichain⟩ hminor

end Sub.S3561s26
