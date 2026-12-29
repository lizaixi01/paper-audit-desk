import Mathlib
import Audit.A3551
import Audit.A3551s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s7

theorem solution : Audit.A3551.claim_7 ↔ Audit.A3551s7.claim_1 := by
  constructor
  · intro h q r n hr hq hn J hJ
    obtain ⟨w, hw⟩ := h q r n hr hq hn J hJ
    exact ⟨w, fun e => congrFun hw e⟩
  · intro h q r n hr hq hn J hJ
    obtain ⟨w, hw⟩ := h q r n hr hq hn J hJ
    exact ⟨w, funext hw⟩

end Sub.S3551s7
