import Audit.A3450
import Audit.A3450s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s36

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3450.claim_36 ↔ Audit.A3450s36.claim_1 := by
  unfold Audit.A3450.claim_36 Audit.A3450s36.claim_1 Audit.A3450s36.canDelete
  constructor
  · intro h vH H _ hH δ hd
    obtain ⟨ε,he,hG⟩ := h δ hd vH H hH
    refine ⟨ε,he,?_⟩
    intro n G _ hedge hcount
    obtain ⟨Q,inst,hQ,hb,hcolor⟩ := hG n G hcount hedge
    exact ⟨Q,inst,hQ,hcolor,hb⟩
  · intro h δ hd vH H _ hH
    obtain ⟨ε,he,hG⟩ := h vH H hH δ hd
    refine ⟨ε,he,?_⟩
    intro n G _ hcount hedge
    obtain ⟨Q,inst,hQ,hcolor,hb⟩ := hG n G hedge hcount
    exact ⟨Q,inst,hQ,hb,hcolor⟩

end Sub.S3450s36
