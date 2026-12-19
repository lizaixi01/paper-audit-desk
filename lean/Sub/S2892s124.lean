import Mathlib
import Audit.A2892
import Audit.A2892s124

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s124

set_option maxHeartbeats 100000 in
theorem containing_eq : Audit.A2892.maContains45 = Audit.A2892s124.containing45 := by
  rfl

set_option maxHeartbeats 100000 in
theorem total_eq : Audit.A2892.maLiftSize = Audit.A2892s124.totalDim := by
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_124 ↔ Audit.A2892s124.claim_1 := by
  unfold Audit.A2892.claim_124 Audit.A2892s124.claim_1
  rw [containing_eq, total_eq]

end Sub.S2892s124
