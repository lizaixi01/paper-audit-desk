import Mathlib
import Audit.A3805
import Audit.A3805s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3805s3

open Real

theorem solution : Audit.A3805.claim_3 ↔ Audit.A3805s3.claim_1 := by
  constructor
  · intro h D p x _ hp hx _
    obtain ⟨hmono, _, heq, hneg⟩ := h p x hp hx
    refine ⟨hmono, ?_, heq.ge.trans hneg⟩
    change HasDerivAt (Audit.A3805.rateL p) _ x
    unfold Audit.A3805s3.hDeriv
    rw [← heq]
    have h0 : x ≠ 0 := ne_of_gt hx
    have h1 : x * p + 1 ≠ 0 := by positivity
    apply DifferentiableAt.hasDerivAt
    unfold Audit.A3805.rateL
    fun_prop (disch := positivity)
  · intro h p x hp hx
    obtain ⟨hm, hd, hn⟩ := h (x + 1) p x (by linarith) hp hx (by linarith)
    refine ⟨hm, ?_, hd.deriv, hd.deriv.le.trans hn⟩
    set y := x + 1
    have hy : 0 < y := by dsimp [y]; linarith
    have h₁ : 1 < y * p + 1 := by linarith [mul_pos hy hp]
    have h₂ : 0 < y * p + 1 := by linarith
    have h₃ := Real.log_lt_sub_one_of_pos (inv_pos.mpr h₂) (inv_ne_one.mpr h₁.ne')
    rw [Real.log_inv, inv_eq_one_div, lt_sub_iff_add_lt] at h₃
    have h₄ := (lt_div_iff₀' h₂).mp h₃
    unfold Audit.A3805.rateL
    apply sub_pos.mpr
    rw [lt_div_iff₀ (sq_pos_of_pos hy)]
    rw [show p / y * y^2 = p*y by field_simp]
    nlinarith only [h₄]

end Sub.S3805s3
