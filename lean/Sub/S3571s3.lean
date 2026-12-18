import Audit.A3571
import Audit.A3571s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3571s3

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3571.claim_3 ↔ Audit.A3571s3.claim_1 := by
  unfold Audit.A3571.claim_3 Audit.A3571s3.claim_1 Audit.A3571.SubG
  constructor
  · intro h τ ht hτ Ω m μ hp X Y hX hXY hXX hY
    exact h Ω μ X Y τ hX hXY hXX ht hτ hY
  · intro h Ω m μ hp X Y τ hX hXY hXX ht hτ hY
    exact h τ ht hτ Ω μ X Y hX hXY hXX hY

end Sub.S3571s3
