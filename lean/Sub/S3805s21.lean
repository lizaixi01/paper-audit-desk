import Mathlib
import Audit.A3805
import Audit.A3805s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3805s21

open Real Set

theorem solution : Audit.A3805.claim_21 ↔ Audit.A3805s21.claim_1 := by
  constructor
  · intro h c1 c2 u v h1 h2 hu hv
    dsimp only
    intro hx
    have hpos : 0 ≤ Real.rpow (1 + c2) u - 1 :=
      sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith))
    rcases hpos.eq_or_lt with he | hb
    · rw [← he, add_zero, zero_add, div_self (by linarith : Real.rpow (1+c1) (v-1) * (1+c1) ≠ 0), Real.log_one]
      simp
    · simpa only [mul_comm] using (h _ hb).2.2 _ hx
  · intro h b hb
    have aux (x : ℝ) (hx : 0 < x) :
        HasDerivAt (Audit.A3805.shiftRate b) (Real.log (1+b/x)-b/x) x := by
      have h' := hasDerivAt_id' x
      have hy := h'.add_const b
      have hr := hy.div h' hx.ne'
      have nz : (x+b)/x ≠ 0 := by positivity
      have ht := hy.mul (hr.log nz)
      have e : 1 + b/x = (x+b)/x := by field_simp
      rw [e]
      refine ht.congr_deriv ?_
      simp only [Pi.div_apply, one_mul, mul_one]
      have hxb : x+b ≠ 0 := by positivity
      field_simp
      <;> ring
    have neg (x : ℝ) (hx : 0 < x) : Real.log (1+b/x)-b/x < 0 := by
      have hi : 1 < 1 + b/x := by linarith [div_pos hb hx]
      linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1+b/x) hi.ne']
    refine ⟨fun x hx => ⟨(aux x hx).deriv, (neg x hx).le⟩, ?_, ?_⟩
    · apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      · exact fun x hx => (aux x hx).continuousAt.continuousWithinAt
      · intro x hx
        have hxx : 0 < x := interior_subset hx
        exact (aux x hxx).deriv.trans_lt (neg x hxx)
    · intro x hx
      have ht := h (x - 1) b 1 1 (by linarith) hb.le le_rfl le_rfl
      have e : 1 + (x-1) = x := by ring
      simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, e, add_sub_cancel_left] at ht
      simpa only [mul_comm] using ht hx

end Sub.S3805s21
