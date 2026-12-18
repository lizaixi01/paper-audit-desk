import Audit.A3551
import Audit.A3551s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s26

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3551.claim_26 ↔ Audit.A3551s26.claim_1 := by
  unfold Audit.A3551.claim_26 Audit.A3551s26.claim_1
  constructor
  · intro h q r hr hq
    obtain ⟨n0,hh⟩ := h q r hr hq
    refine ⟨n0,?_⟩
    intro n hn J L θ c hθ hJ hL ht hRel
    obtain ⟨J',Φ,hL',hD,hJ',hP,hN⟩ := hh n θ c J L hn hθ hJ hL ht hRel
    exact ⟨J',Φ,hL',fun e => congrFun hD e,hJ',hP,hN⟩
  · intro h q r hr hq
    obtain ⟨n0,hh⟩ := h q r hr hq
    refine ⟨n0,?_⟩
    intro n θ c J L hn hθ hJ hL ht hRel
    obtain ⟨J',Φ,hL',hD,hJ',hP,hN⟩ := hh n hn J L θ c hθ hJ hL ht hRel
    exact ⟨J',Φ,hL',funext hD,hJ',hP,hN⟩

end Sub.S3551s26
