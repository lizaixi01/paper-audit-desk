import Mathlib
import Audit.A3805
import Audit.A3805s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3805s5

open Real

theorem solution : Audit.A3805.claim_5 ↔ Audit.A3805s5.claim_1 := by
  constructor
  · intro h x p hx hp
    exact (h p x hp hx).1
  · intro h p x hp hx
    refine ⟨h x p hx hp, ?_, by positivity⟩
    have h1 : x * p + 1 ≠ 0 := by positivity
    have hx' := hasDerivAt_id' x
    have hp' := hx'.mul_const p
    have hv := hp'.add_const 1
    have hn := hp'.mul (((hx'.const_mul 3).mul_const p |>.const_add 2).sub ((hx'.pow 2).mul_const p))
    have hd := (hv.pow 2).const_mul 2
    have hq := hn.div hd (by change 2 * (x*p+1)^2 ≠ 0; positivity)
    refine ((hv.log h1).sub hq).deriv.trans ?_
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.div_apply, one_mul, pow_one]
    field_simp
    <;> ring

end Sub.S3805s5
