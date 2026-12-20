import Mathlib
import Audit.A5510
import Audit.A5510s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5510s9

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5510.claim_9 ↔ Audit.A5510s9.claim_1 := by
  unfold Audit.A5510.claim_9 Audit.A5510s9.claim_1
  constructor
  · intro h A r R he hs
    let r' : Audit.A5510.Res Audit.A5510.U52 := ⟨r.mul,r.imp,r.comm,r.assoc,r.one,r.adjoint⟩
    exact h A r' R he hs
  · intro h A r R he hs
    let r' : Audit.A5510s9.Resid Audit.A5510s9.Val := ⟨r.mul,r.imp,r.comm,r.assoc,r.unit,r.adj⟩
    exact h A r' R he hs

end Sub.S5510s9
