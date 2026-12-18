import Audit.A3633
import Audit.A3633s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3633s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3633.claim_6 ↔ Audit.A3633s6.claim_1 := by
  unfold Audit.A3633.claim_6 Audit.A3633s6.claim_1 Audit.A3633.SubG
  constructor
  · intro h τ ht hτ Ω m μ hp X Y hX hXY hXX hY
    exact h Ω μ X Y τ hX hXY hXX ht hτ hY
  · intro h Ω m μ hp X Y τ hX hXY hXX ht hτ hY
    exact h τ ht hτ Ω μ X Y hX hXY hXX hY

end Sub.S3633s6
