import Mathlib
import Audit.A3520
import Audit.A3520s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3520s2

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3520.claim_2 ↔ Audit.A3520s2.claim_1 := by
  unfold Audit.A3520.claim_2 Audit.A3520s2.claim_1 Audit.A3520.shiftP
  constructor
  · intro h L hL hbar hh Q hQ hd
    have v := h L hL hbar hh Q hQ hd
    rw [Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.X_comp, Polynomial.X_comp, Polynomial.X_comp] at v
    exact v
  · intro h L hL hbar hh Q hQ hd
    rw [Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.X_comp, Polynomial.X_comp, Polynomial.X_comp]
    exact h L hL hbar hh Q hQ hd

end Sub.S3520s2
