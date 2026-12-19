import Mathlib
import Audit.A4259
import Audit.A4259s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7583

-- Both directions preserve the grid and the step of the same positive corner.
theorem solution : Audit.A4259.claim_4 ↔ Audit.A4259s4.claim_1 := by
  constructor
  · intro h δ hd
    obtain ⟨N,hN,grid⟩ := h δ hd
    refine ⟨N,hN,fun A hA size => ?_⟩
    obtain ⟨x,y,d,step,base,right,up⟩ := grid A hA size
    exact ⟨x,y,d,step,base,right,up⟩
  · intro h δ hd
    obtain ⟨N,hN,grid⟩ := h δ hd
    refine ⟨N,hN,fun A hA size => ?_⟩
    obtain ⟨x,y,d,step,base,right,up⟩ := grid A hA size
    exact ⟨x,y,d,step,base,right,up⟩

end Sub.S7583
