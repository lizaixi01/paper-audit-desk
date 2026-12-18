import Mathlib
import Audit.A3306
import Audit.A3306s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s37

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3306.claim_37 ↔ Audit.A3306s37.claim_1 := by
  unfold Audit.A3306.claim_37 Audit.A3306s37.claim_1 Audit.A3306.stepsL
  constructor
  · intro h q
    exact h q
  · intro h q
    exact h q

end Sub.S3306s37
