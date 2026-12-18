import Mathlib
import Audit.A2223
import Audit.A2223s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2223s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2223.claim_1 ↔ Audit.A2223s1.claim_1 := by
  unfold Audit.A2223.claim_1 Audit.A2223s1.claim_1 Audit.A2223.printedPoly Polynomial.IsRoot
  change (2 : ℤ)^5 - 5*2^3 + 5*2+2 = 0 ↔
    (Polynomial.X^5 - 5*Polynomial.X^3 + 5*Polynomial.X+2 : Polynomial ℤ).eval 2 = 0
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat 5 2, Polynomial.eval_ofNat 2 2]

end Sub.S2223s1
