import Mathlib
import Audit.A2739
import Audit.A2739s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s4

open Audit.A2739
open Audit.A2739s4

open scoped ComplexConjugate

theorem solution : Audit.A2739.claim_4 ↔ Audit.A2739s4.claim_1 := by
  constructor
  · intro h
    constructor
    · intro u v
      simpa [Real.norm_eq_abs, sq_abs] using h ℝ u v
    · intro u v
      rw [Complex.normSq_eq_norm_sq]
      exact h ℂ u v
  · intro h K _ u v
    have hr := h.1 (RCLike.re u) (RCLike.re v)
    have hi := h.1 (RCLike.im u) (RCLike.im v)
    rw [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im, RCLike.norm_sq_eq_def]
    simp only [map_add, mul_neg, sub_neg_eq_add]
    nlinarith only [hr, hi]

end Sub.S2739s4
