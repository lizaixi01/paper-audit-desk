import Mathlib
import Audit.A2495
import Audit.A2495s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2495s13

theorem solution : Audit.A2495.claim_13 ↔ Audit.A2495s13.claim_1 := by
  unfold Audit.A2495.claim_13 Audit.A2495s13.claim_1
  refine forall_congr' fun m => imp_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  exact not_congr (Iff.intro Nat.mod_eq_zero_of_dvd Nat.dvd_of_mod_eq_zero)

end Sub.S2495s13
