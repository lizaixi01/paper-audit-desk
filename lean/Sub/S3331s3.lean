import Mathlib
import Audit.A3331
import Audit.A3331s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3331s3

open Audit.A3331 Audit.A3331s3 Complex MeasureTheory Set

private noncomputable def H (l : ℝ) (s : ℂ) := ∫ u in Ioi (0:ℝ), hankelKernel l s u

private theorem expression (l : ℝ) (s : ℂ) :
    degGamma l s = dint l s := by
  simp only [degGamma,dint,dkernel,param,one_div,ofReal_neg,ofReal_inv,ofReal_add,ofReal_one,ofReal_mul]

private theorem ordinary (l : ℝ) (s : ℂ) :
    (∫ t : ℝ in Ioi 0, (t : ℂ)^(s-1) / (((1+t : ℝ) : ℂ)^(((1/l):ℝ):ℂ))) = H l s := by
  simp only [H,hankelKernel,param,one_div,ofReal_inv,ofReal_add,ofReal_one]

private theorem betaForm (l : ℝ) (s : ℂ) :
    betaFun s ((((1/l):ℝ):ℂ) - s) = H l s := by
  unfold betaFun
  rw [add_sub_cancel]
  exact ordinary l s

private theorem negativePower (l : ℝ) (s : ℂ) :
    (∫ t : ℝ in Ioi 0, ((t : ℂ)^(s-1)) * (((1+t : ℝ) : ℂ)^((-(1/l):ℝ):ℂ))) = H l s := by
  simp only [H,hankelKernel,param,one_div,ofReal_neg,ofReal_inv,ofReal_add,ofReal_one,cpow_neg,div_eq_mul_inv,one_mul]

private theorem quotient (l : ℝ) (s : ℂ) :
    (l:ℂ)^(-s) * (Gamma s * Gamma ((((1/l):ℝ):ℂ) - s) / Gamma (((1/l):ℝ):ℂ)) =
      dgamma l s := by
  simp only [dgamma,param,one_div,ofReal_inv,mul_div_assoc]

private theorem betaQuotient (l : ℝ) (s : ℂ) (p : stripG l s) :
    (l:ℂ)^(-s) * betaIntegral s (param l-s) = dgamma l s := by
  have q : 0 < (param l-s).re := by
    rw [sub_re]
    apply sub_pos.mpr
    simpa only [param,← ofReal_inv,ofReal_re] using p.2
  rw [betaIntegral_eq_Gamma_mul_div _ _ p.1 q,add_sub_cancel,dgamma,← mul_div_assoc]

private theorem gammaNe (l : ℝ) (s : ℂ) (g : good l) (p : stripG l s) :
    dgamma l s ≠ 0 := by
  have a : (param l).re = l⁻¹ := by rw [param,← ofReal_inv,ofReal_re]
  have b : 0 < (param l-s).re := by
    rw [sub_re,a]
    exact sub_pos.mpr p.2
  unfold dgamma
  apply div_ne_zero
  · exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr g.1.ne')))
      (mul_ne_zero (Gamma_ne_zero_of_re_pos p.1) (Gamma_ne_zero_of_re_pos b))
  · exact Gamma_ne_zero_of_re_pos (by rw [a]; exact p.1.trans p.2)

theorem solution : Audit.A3331.claim_3 ↔ Audit.A3331s3.claim_1 := by
  constructor
  · intro h l s h0 h1 u v
    rw [one_div] at v
    obtain ⟨_,_,eq,_,gf,tail⟩ := h l ⟨h0,h1⟩ s ⟨u,v⟩
    refine ⟨⟨rfl,rfl⟩,⟨?_,?_,?_⟩,?_⟩
    · rw [expression,ordinary]
      exact eq
    · rw [expression,betaForm]
      exact eq
    · rw [expression,quotient]
      exact gf
    · rw [expression,gf,negativePower]
      exact tail
  · intro h l g s p
    obtain ⟨_,⟨eq,_,gf⟩,tail⟩ := h l s g.1 g.2 p.1 (by rw [one_div]; exact p.2)
    rw [expression,ordinary] at eq
    rw [expression,quotient] at gf
    rw [expression,gf,negativePower] at tail
    have nz : dint l s ≠ 0 := gf.symm ▸ gammaNe l s g p
    refine ⟨?_,?_,eq,gf.trans (betaQuotient l s p).symm,gf,tail⟩
    · by_contra bad
      exact nz (integral_undef bad)
    · by_contra bad
      have zero : H l s = 0 := integral_undef bad
      rw [zero,mul_zero] at eq
      exact nz eq

end Sub.S3331s3
