import Mathlib
import Audit.A2531

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7705

open Audit.A2531

open PowerSeries Finset

theorem dbinP (a : ℝ) : PowerSeries.derivative (binP a) = C a * binP (a - 1) := by
  ext n
  rw [coeff_derivative, coeff_C_mul]
  have h := Ring.choose_smul_choose a (Nat.le_add_left 1 n)
  simpa [binP, binomialSeries_coeff, nsmul_eq_mul, mul_comm] using h

theorem dexpBin (a : ℝ) : PowerSeries.derivative (degE 0 a) = C a * degE 0 a := by
  have hp : binP (a-1) * (1 + X) = binP a := by
    have hone : binP 1 = 1 + X := by
      simpa [binP] using (binomialSeries_nat (A := ℝ) (R := ℝ) 1)
    rw [← hone, binP, binP, ← binomialSeries_add, sub_add_cancel]
    rfl
  have hsub : PowerSeries.subst (deltaE 0) (1 + X : ℝ⟦X⟧) = exp ℝ := by
    rw [subst_add (hsE 0), subst_X (hsE 0), ← coe_substAlgHom (hsE 0) (R := ℝ), map_one, del0]
    ring
  unfold degE
  rw [derivative_subst (hsE 0), dbinP, subst_mul (hsE 0), subst_C, mul_assoc,
    show PowerSeries.derivative (deltaE 0) = exp ℝ by
      rw [del0, map_sub, derivative_exp, derivative_one, sub_zero],
    ← hsub, ← subst_mul (hsE 0), hp]
  rfl

theorem egExpBin (a : ℝ) (n : ℕ) : eg (degE 0 a) n = a ^ n := by
  induction n with
  | zero =>
    rw [eg, coeff_zero_eq_constantCoeff_apply, degE, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (delZ 0), binZ]
    simp
  | succ n ih =>
    have hd := congrArg (coeff n) (dexpBin a)
    rw [coeff_derivative, coeff_C_mul] at hd
    rw [eg, Nat.factorial_succ, pow_succ, ← ih, eg]
    push_cast
    linear_combination (n.factorial : ℝ) * hd

-- On composing the degenerate logarithm with exp(X)-1, the positive-degree
-- exponential coefficients are consecutive powers of the parameter.
theorem egLogExp (a : ℝ) (j : ℕ) : eg ((logD a).subst (deltaE 0)) (j+1) = a^j := by
  by_cases ha : a = 0
  · subst a
    rw [leInv]
    cases j <;> simp [eg, coeff_X]
  have h : (logD a).subst (deltaE 0) = C a⁻¹ * (degE 0 a - 1) := by
    rw [logD, ite_eq_right ha, splitLog, subst_mul (hsE 0), subst_C,
      subst_sub (hsE 0), ← coe_substAlgHom (hsE 0) (R := ℝ), map_one, coe_substAlgHom]
    rfl
  rw [h, eg, coeff_C_mul, map_sub, coeff_one, ite_eq_right (by omega), sub_zero]
  have he := egExpBin a (j+1)
  rw [eg, pow_succ] at he
  rw [mul_left_comm, he]
  field_simp

theorem prove_claim_2 : Audit.A2531.claim_2 := by
  intro a n
  have hcomp := compEG ((logD a).subst (deltaE 0)) (logD 0) (logZ 0) (n+1)
  rw [subst_comp_subst_apply (hsE 0) (hsL 0), elInv, X_subst, sum_range_succ'] at hcomp
  have hz : conn (logD 0) (n+1) 0 = 0 := by simp [conn, eg]
  simp only [hz, mul_zero, add_zero, egLogExp] at hcomp
  rw [← hcomp, degenerateDaehee, pow_one,
    show binP 0 = 1 by simp [binP, binomialSeries_zero], mul_one, eg, eg, dropX,
    coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

end Sub.S7705
