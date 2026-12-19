import Audit.A3447
import Audit.A3447s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3447s14

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3447.claim_14 ↔ Audit.A3447s14.claim_1 := by
  unfold Audit.A3447.claim_14 Audit.A3447s14.claim_1
  constructor
  · intro h p m n hpar K _ _ _ hc u g hu h0 hg
    exact (h p m n hpar.1 hpar.2.1 hpar.2.2 K hc g hg u h0 hu).symm
  · intro h p m n hp hm hn K _ _ _ hc g hg u h0 hu
    exact (h p m n ⟨hp,hm,hn⟩ K hc u g hu h0 hg).symm

end Sub.S3447s14
