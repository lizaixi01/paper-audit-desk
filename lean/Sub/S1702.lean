import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S1702

theorem solution : Audit.A1634.claim_4 := by
  intro K _ _ n hn
  simpa using (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn K).symm

end Sub.S1702
