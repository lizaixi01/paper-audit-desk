import Mathlib
import Audit.A3500
import Audit.A3500s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s16

open scoped BigOperators

theorem solution : Audit.A3500.claim_16 ↔ Audit.A3500s16.claim_1 := by
  unfold Audit.A3500.claim_16 Audit.A3500s16.claim_1
  constructor
  · intro h q pa pb pac hpb hpb1 hpac hpa hpa' he
    simpa only [he] using h q pa pb pac hpb hpb1 hpac hpa hpa' he
  · intro h q pa pb pac hpb hpb1 hpac hpa hpa' he
    rw [he]
    exact h q pa pb pac hpb hpb1 hpac hpa hpa' he

end Sub.S3500s16
