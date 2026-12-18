import Audit.A3807
import Audit.A3807s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3807s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3807.claim_6 ↔ Audit.A3807s6.claim_1 := by
  unfold Audit.A3807.claim_6 Audit.A3807s6.claim_1
  constructor
  · intro h n k d C hc
    obtain ⟨a,b,c,e,f⟩ := h n k d C hc
    exact ⟨a,fun hn hp => b hp hn,c,e,f⟩
  · intro h n k d C hc
    obtain ⟨a,b,c,e,f⟩ := h n k d C hc
    exact ⟨a,fun hp hn => b hn hp,c,e,f⟩

end Sub.S3807s6
