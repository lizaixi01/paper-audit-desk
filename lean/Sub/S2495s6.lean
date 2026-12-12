import Mathlib
import Audit.A2495
import Audit.A2495s6

set_option autoImplicit false

namespace Sub.S2495s6

theorem solution : Audit.A2495.claim_6 ↔ Audit.A2495s6.claim_1 := by
  have hnot : ¬ Audit.A2495s6.claim_1 := by
    intro h
    have hpoly := h.2.2.2.2.2.2.2.1
    have h0 := congrArg (Polynomial.eval (0 : ZMod 3)) hpoly
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one] at h0
    exact absurd h0 (by decide)
  exact ⟨fun h => absurd h Audit.A2495.refute_claim_6, fun h => absurd h hnot⟩

end Sub.S2495s6
