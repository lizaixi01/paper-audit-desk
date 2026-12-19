import Mathlib
import Audit.A4765
import Audit.A4765s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4765s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4765.claim_1 ↔ Audit.A4765s1.claim_1 := by
  unfold Audit.A4765.claim_1 Audit.A4765s1.claim_1 Audit.A4765.tnorm Audit.A4765.annihilates
  constructor
  · intro h L _ _ T htop hmono hcomm hassoc
    obtain ⟨ht,hc,ha,hm₁,hm₂,hbot₁,hbot₂,hinf⟩ := h L T ⟨htop,fun x _ _ hyz => hmono x _ _ hyz,hcomm,hassoc⟩
    exact ⟨ht,fun x y z hxy => hm₁ z hxy,fun x => ⟨hbot₁ x,hbot₂ x⟩,hinf⟩
  · intro h L _ _ T hT
    obtain ⟨htop,hmono,hcomm,hassoc⟩ := hT
    obtain ⟨ht,hm,hbot,hinf⟩ := h L T htop (fun x _ _ hyz => hmono x hyz) hcomm hassoc
    exact ⟨ht,hcomm,hassoc,fun z _ _ hxy => hm _ _ z hxy,hmono,fun x => (hbot x).1,fun x => (hbot x).2,hinf⟩

end Sub.S4765s1
