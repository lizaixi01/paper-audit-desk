import Mathlib
import Audit.A3633
import Audit.A3633s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3633s12

open scoped BigOperators

theorem solution : Audit.A3633.claim_12 ↔ Audit.A3633s12.claim_1 := by
  unfold Audit.A3633.claim_12 Audit.A3633s12.claim_1 Audit.A3633.IsCDPd Audit.A3633.IsProb Audit.A3633.PosSupport Audit.A3633.DsubGd Audit.A3633.KLd Audit.A3633.adaptiveJoint Audit.A3633.prefixOf Audit.A3633s12.cdp Audit.A3633s12.law Audit.A3633s12.positive Audit.A3633s12.divSubG Audit.A3633s12.expLoss Audit.A3633s12.loss Audit.A3633s12.joint Audit.A3633s12.history
  rfl

end Sub.S3633s12
