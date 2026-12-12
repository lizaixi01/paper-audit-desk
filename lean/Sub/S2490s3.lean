import Mathlib
import Audit.A2490
import Audit.A2490s3

set_option autoImplicit false

namespace Sub.S2490s3

theorem solution : Audit.A2490.claim_3 ↔ Audit.A2490s3.claim_1 := by
  have h1 : ¬ Audit.A2490.claim_3 := Audit.A2490.refute_claim_3
  have h2 : ¬ Audit.A2490s3.claim_1 := by
    intro h
    have a := h 0 (by norm_num) 2 (by norm_num) 0 (by norm_num [Complex.exp_zero])
    have b : (Audit.A2490s3.Ffun (0 : ℂ) (0 : ℂ)) ^ 2 = 1 := by
      norm_num [Audit.A2490s3.Ffun, Complex.exp_zero]
    rw [b] at a
    norm_num at a
  constructor
  · intro h
    exact (h1 h).elim
  · intro h
    exact (h2 h).elim

end Sub.S2490s3
