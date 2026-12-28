import Mathlib
import Audit.A3515
import Audit.A3515s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3515s7

theorem solution : Audit.A3515.claim_7 ↔ Audit.A3515s7.claim_1 := by
  unfold Audit.A3515.claim_7 Audit.A3515s7.claim_1
  simp only [one_mul, Audit.A3515.c4colorings, Audit.A3515s7.c4Colorings,
    Fintype.card_subtype]

end Sub.S3515s7
