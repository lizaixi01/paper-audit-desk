import Audit.A10337
import Audit.A10337s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10570

-- Both sides use the same positive index interval. Expand the filtered
-- product as a double sum with an indicator and move the casts inside.
theorem solution : Audit.A10337.claim_1 ↔ Audit.A10337s1.claim_1 := by
  unfold Audit.A10337.claim_1 Audit.A10337s1.claim_1
  constructor <;> intro h <;>
    simpa only [Audit.A10337.mobiusSum, Audit.A10337.mobiusPairs, Audit.A10337.psi,
      Finset.sum_filter, Finset.sum_product, Nat.cast_mul, Nat.cast_pow, one_div] using h

end Sub.S10570
