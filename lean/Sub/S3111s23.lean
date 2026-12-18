import Audit.A3111
import Audit.A3111s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s23

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3111.claim_23 ↔ Audit.A3111s23.claim_1 := by
  unfold Audit.A3111.claim_23 Audit.A3111s23.claim_1
  constructor
  · intro h n m hn N hs
    exact ⟨(h n m hn N hs).2,(h n m hn N hs).1⟩
  · intro h n m hn N hs
    exact ⟨(h n m hn N hs).2,(h n m hn N hs).1⟩

end Sub.S3111s23
