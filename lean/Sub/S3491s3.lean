import Mathlib
import Audit.A3491
import Audit.A3491s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s3

open scoped BigOperators

theorem solution : Audit.A3491.claim_3 ↔ Audit.A3491s3.claim_1 := by
  unfold Audit.A3491.claim_3 Audit.A3491s3.claim_1
  unfold Audit.A3491.dualModule Audit.A3491.dualSMul Audit.A3491.bohrSpace Audit.A3491.freqSet Audit.A3491.evalChar Audit.A3491s3.characterModule Audit.A3491s3.scalarChar Audit.A3491s3.bohr Audit.A3491s3.freq Audit.A3491s3.atChar
  rfl

end Sub.S3491s3
