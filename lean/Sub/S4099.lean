import Audit.A3034
import Audit.A3034s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4099

open Audit.A3034 Audit.A3034s36
open scoped Classical
open Finset

open Complex MeasureTheory Set
open scoped Real

theorem gamma_integral_agrees {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    degenGamma l s = dgamma l s := by
  rw [← dint_dgamma hl hs]
  simp only [degenGamma, dint, dkernel, param, one_div, ofReal_inv]

theorem signed_jump (s : ℂ) :
    cexp (I * (π : ℂ) * (s-1)) - cexp (-I * (π : ℂ) * (s-1)) = -jumpSin s := by
  have h := jump_formula (s-1)
  rw [ofReal_neg, mul_neg, ← neg_mul] at h
  rw [h, jumpSin, jumpSin, mul_sub, mul_one, Complex.sin_sub_pi, mul_neg]

theorem cuts_integral_agrees {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    hankelIntegral l s = pValue l s := by
  obtain ⟨_, _, ee, ep⟩ := values_on_strip hl hs
  rw [ep, ee, scaledD, (scaled_integral hl hs).2, ← neg_mul, ← integral_const_mul]
  unfold hankelIntegral
  congr 1
  funext x
  rw [signed_jump, one_div, ofReal_inv, hankelKernel, param, ← mul_div_assoc, mul_comm _ (-jumpSin s)]

theorem solution : Audit.A3034.claim_36 ↔ Audit.A3034s36.claim_1 := by
  constructor
  · intro h l s hl hu hs ht
    have hr : stripG l s := ⟨hs, by simpa only [one_div] using ht⟩
    rw [gamma_integral_agrees hl hr, cuts_integral_agrees hl hr]
    exact (h l ⟨hl,hu⟩ s hr).2.2
  · intro h l hl s hs
    have he := h l s hl.1 hl.2 hs.1 (by simpa only [one_div] using hs.2)
    rw [gamma_integral_agrees hl.1 hs, cuts_integral_agrees hl.1 hs] at he
    refine ⟨(values_on_strip hl.1 hs).2.1, ?_, he⟩
    have hn : (l : ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.1.ne'))
    intro hz
    apply mul_ne_zero hn (dgamma_ne hl.1 (strip_reg hs))
    rw [he, hz, div_zero, zero_mul]

end Sub.S4099
