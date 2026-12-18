import Audit.A3109
import Audit.A3109s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3109s15

open scoped ComplexOrder NNReal

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3109.claim_15 ↔ Audit.A3109s15.claim_1 := by
  unfold Audit.A3109.claim_15 Audit.A3109s15.claim_1 Audit.A3109.youngGeom
    Audit.A3109s15.geometricMean Audit.A3109s15.expR
  rfl

end Sub.S3109s15
