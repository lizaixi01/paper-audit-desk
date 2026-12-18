import Audit.A3410
import Audit.A3410s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3410s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3410.claim_6 ↔ Audit.A3410s6.claim_1 := by
  unfold Audit.A3410.claim_6 Audit.A3410s6.claim_1
  constructor
  · intro h V iV dV v0 v1 vz h01 h0z h1z d hd m E hE z hz h1
    exact h d hd V v0 v1 vz h01 h0z h1z m E hE z hz h1
  · intro h d hd V iV dV v0 v1 vz h01 h0z h1z m E hE z hz h1
    exact h V v0 v1 vz h01 h0z h1z d hd m E hE z hz h1

end Sub.S3410s6
