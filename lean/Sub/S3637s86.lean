import Audit.A3637
import Audit.A3637s86

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3637s86

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3637.claim_86 ↔ Audit.A3637s86.claim_1 := by
  unfold Audit.A3637.claim_86 Audit.A3637s86.claim_1
  constructor
  · intro h K _ γ hd π hp m hm
    obtain ⟨D,U,T,hD,hU,hn,hT,ht,h1,h2,h3⟩ := h K γ hd π hp m hm
    exact ⟨D,U,T,ht,hT,hD,hU,hn,h1,h2,h3⟩
  · intro h K _ γ hd π hp m hm
    obtain ⟨D,U,T,ht,hT,hD,hU,hn,h1,h2,h3⟩ := h K γ hd π hp m hm
    exact ⟨D,U,T,hD,hU,hn,hT,ht,h1,h2,h3⟩

end Sub.S3637s86
