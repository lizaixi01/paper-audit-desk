import Mathlib
import Audit.A3828
import Audit.A3828s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3828s16

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3828.claim_16 ↔ Audit.A3828s16.claim_1 := by
  constructor
  · intro h d e m K hK hd
    exact h d e ⟨m,K,hK⟩ hd
  · intro h d e N hd
    exact h d e N.count N.operators N.complete hd

end Sub.S3828s16
