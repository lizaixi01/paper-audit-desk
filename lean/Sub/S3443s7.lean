import Audit.A3443
import Audit.A3443s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_7 ↔ Audit.A3443s7.claim_1 := by
  unfold Audit.A3443.claim_7 Audit.A3443s7.claim_1
  constructor
  · intro h p s m n N hp hs hm hn hN F _ _ _ hF hr α hα
    obtain ⟨h0,h1⟩ := h p s m n N hp hs hm hn hN F hF hr α hα
    exact ⟨fun k hk => ⟨(h1 k hk).2,(h1 k hk).1⟩,h0⟩
  · intro h p s m n N hp hs hm hn hN F _ _ _ hF hr α hα
    obtain ⟨h1,h0⟩ := h p s m n N hp hs hm hn hN F hF hr α hα
    exact ⟨h0,fun k hk => ⟨(h1 k hk).2,(h1 k hk).1⟩⟩

end Sub.S3443s7
