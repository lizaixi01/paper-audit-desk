import Mathlib
import Audit.A2532
import Audit.A2532s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2532s10

open PowerSeries Audit.A2532

private theorem binStep (x : ℝ) (n : ℕ) :
    Ring.choose x (n + 1) * ((n : ℝ) + 1) = Ring.choose x n * (x - (n : ℝ)) := by
  have eq : (descPochhammer ℤ (n+1)).smeval x =
      (descPochhammer ℤ n).smeval x * (x - (n : ℝ)) := by
    rw [descPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp
  simp only [Ring.descPochhammer_eq_factorial_smul_choose,nsmul_eq_mul,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at eq
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  linear_combination eq

private theorem binDiff (x : ℝ) :
    derivative (binP x) * (1 + X) = C x * binP x := by
  ext n
  rw [mul_add,mul_one,map_add,coeff_derivative,coeff_C_mul]
  have step : coeff (R:=ℝ) n (derivative (binP x) * X) =
      (n : ℝ) * coeff n (binP x) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]
  rw [step]
  simp only [binP,binomialSeries_coeff,smul_eq_mul,mul_one]
  linear_combination binStep x n

private theorem oneSubst (g : ℝ⟦X⟧) :
    subst g (1 : ℝ⟦X⟧) = 1 := by
  rw [← map_one (C (R:=ℝ)),subst_C,map_one,map_one]

private theorem logDiff (a : ℝ) :
    derivative (logD a) * (1 + X) = 1 + C a * logD a := by
  by_cases h : a = 0
  · subst a
    have ht := elInv 0
    rw [del0,subst_sub (hsL 0),oneSubst] at ht
    have df := congrArg (fun f : ℝ⟦X⟧ => derivative f) (elInv 0)
    rw [derivative_X,derivative_subst (hsL 0),del0,map_sub,
        derivative_exp,derivative_one,sub_zero] at df
    rw [map_zero,zero_mul,add_zero,mul_comm,add_comm,← sub_eq_iff_eq_add.mp ht]
    exact df
  · rw [logD,if_neg h,splitLog,Derivation.leibniz,derivative_C,
        smul_zero,add_zero,smul_eq_mul,map_sub,derivative_one,sub_zero,
        mul_assoc,binDiff,←mul_assoc (C a),←map_mul,mul_inv_cancel₀ h,map_one,
        ←mul_assoc (C a⁻¹),←map_mul,inv_mul_cancel₀ h,map_one]
    ring

private theorem deltaDiff (a : ℝ) :
    derivative (deltaE a) * (1 + C a * X) = 1 + deltaE a := by
  have h := congrArg (fun f : ℝ⟦X⟧ => subst (deltaE a) f) (logDiff a)
  change subst (deltaE a) (derivative (logD a) * (1 + X)) =
    subst (deltaE a) (1 + C a * logD a) at h
  rw [subst_mul (hsE a),subst_add (hsE a),subst_X (hsE a),
      oneSubst,subst_add (hsE a),oneSubst,subst_mul (hsE a),subst_C,leInv] at h
  have h' : subst (deltaE a) (derivative (logD a)) * derivative (deltaE a) = 1 := by
    rw [←derivative_subst (hsE a),leInv,derivative_X]
  change subst (deltaE a) (derivative (logD a)) * (1 + deltaE a) =
    1 + C a * X at h
  rw [←h,←mul_assoc,mul_comm _ (subst _ _),h',one_mul]

private theorem expDiff (a x : ℝ) :
    derivative (degE a x) * (1 + C a * X) = C x * degE a x := by
  unfold degE
  rw [derivative_subst (hsE a),mul_assoc,deltaDiff]
  have h := congrArg (fun f : ℝ⟦X⟧ => subst (deltaE a) f) (binDiff x)
  change subst (deltaE a) (derivative (binP x) * (1 + X)) =
    subst (deltaE a) (C x * binP x) at h
  rw [subst_mul (hsE a),subst_add (hsE a),oneSubst,subst_X (hsE a),
      subst_mul (hsE a),subst_C] at h
  exact h

private theorem egDiff (a : ℝ) (f : ℝ⟦X⟧) (n : ℕ) :
    eg (derivative f * (1 + C a * X)) n = eg f (n+1) + (n : ℝ) * a * eg f n := by
  have step : coeff n (derivative f * X) = (n : ℝ) * coeff n f := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]
  unfold eg
  rw [mul_add,mul_one,←mul_assoc,mul_comm (derivative f) (C a),mul_assoc,
    map_add,coeff_C_mul,step,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

private theorem egC (a : ℝ) (f : ℝ⟦X⟧) (n : ℕ) :
    eg (C a * f) n = a * eg f n := by
  rw [eg,coeff_C_mul,eg]
  ring

private theorem connStep (a : ℝ) (n k : ℕ) :
    conn (logD a) (n+1) (k+1) = conn (logD a) n k +
      (((k : ℝ)+1)*a-(n : ℝ)) * conn (logD a) n (k+1) := by
  have h := egDiff 1 ((logD a)^(k+1)) n
  rw [map_one,one_mul,mul_one,derivative_pow,Nat.add_sub_cancel,mul_assoc,
    logDiff,mul_add,mul_one] at h
  have t : (↑(k+1 : ℕ) : ℝ⟦X⟧) = C ((k:ℝ)+1) := by
    rw [Nat.cast_succ,map_add,map_one,map_natCast]
  have hc : C ((k:ℝ)+1) * logD a ^ k * (C a * logD a) =
      C ((k:ℝ)+1) * (C a * logD a ^ (k+1)) := by rw [pow_succ]; ring
  rw [t,hc] at h
  rw [show ∀ f g : ℝ⟦X⟧, eg (f+g) n = eg f n + eg g n by
      intros; simp only [eg,map_add,mul_add],egC,egC,egC] at h
  unfold conn
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination -h

private theorem egExp (a x : ℝ) (n : ℕ) :
    eg (degE a x) n = ∏ i ∈ Finset.range n, (x - (i:ℝ)*a) := by
  induction n with
  | zero =>
    have h := compEG (binP x) (deltaE a) (delZ a) 0
    simpa [degE,conn,eg,binZ,coeff_zero_eq_constantCoeff] using h
  | succ n ih =>
    rw [Finset.prod_range_succ,←ih]
    have h := egDiff a (degE a x) n
    rw [expDiff,egC] at h
    linear_combination -h

private theorem egBin (x : ℝ) (n : ℕ) :
    eg (binP x) n = ∏ i ∈ Finset.range n, (x - (i:ℝ)) := by
  induction n with
  | zero => simp [eg,coeff_zero_eq_constantCoeff,binZ]
  | succ n ih =>
    rw [Finset.prod_range_succ,←ih]
    have h := egDiff 1 (binP x) n
    rw [map_one,one_mul,mul_one,binDiff,egC] at h
    linear_combination -h

private theorem egDelta (a : ℝ) (n : ℕ) :
    eg (deltaE a) (n+1) = ∏ i ∈ Finset.range (n+1), ((1:ℝ) - (i:ℝ)*a) := by
  have h : binP 1 = 1 + X := by
    simpa [binP,add_comm] using (binomialSeries_nat (A:=ℝ) (R:=ℝ) 1)
  rw [←egExp,degE,h,subst_add (hsE a),oneSubst,subst_X (hsE a)]
  simp [eg]

private theorem shiftConn (a : ℝ) (n : ℕ) :
    conn (logD a) (n+1) 1 = eg (logD a) (n+1) := by
  simp [conn]


open Audit.A2532s10

private theorem stir_eq (a : ℝ) (n k : ℕ) : S1lam n k a = conn (logD a) n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [S1lam,conn,eg]
    | succ k => simp [S1lam,conn,eg,coeff_zero_eq_constantCoeff,logZ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [S1lam,ih]
      cases n <;> simp [conn,eg]
    | succ k =>
      rw [S1lam,ih,ih,connStep]

private theorem bin_eq (x : ℝ) : onePlusTPowSeries x = binP x := by
  ext n
  have he := egBin x n
  rw [onePlusTPowSeries,coeff_mk,descLam]
  simp only [mul_one,←he,eg]
  field_simp

private theorem exp_eq (a x : ℝ) : expLamSeries x a = degE a x := by
  ext n
  rw [expLamSeries,coeff_mk,descLam,←egExp,eg]
  field_simp

private theorem ratio_eq (a : ℝ) : ratioBaseSeries a = dropX (deltaE a) := by
  ext n
  rw [ratioBaseSeries,coeff_mk,descLam,←egDelta,eg,dropX,coeff_mk]
  field_simp

private theorem log_eq (a : ℝ) : logOverTSeries a = dropX (logD a) := by
  ext n
  rw [logOverTSeries,coeff_mk,stir_eq,shiftConn,eg,dropX,coeff_mk]
  field_simp

theorem solution : Audit.A2532.claim_10 ↔ Audit.A2532s10.claim_1 := by
  have dh (n : ℕ) (a : ℝ) (r : ℕ) (x : ℝ) :
      degDaehee n a r x = eg (degenerateDaehee a x r) n := by
    rw [degDaehee,log_eq,bin_eq]
    rfl
  have be (n : ℕ) (a : ℝ) (r : ℕ) (x : ℝ) :
      degBernoulli n a r x = eg (degenerateBernoulli a x r) n := by
    rw [degBernoulli,ratio_eq,exp_eq]
    rfl
  unfold Audit.A2532.claim_10 Audit.A2532s10.claim_1
  simp only [dh, be, stir_eq]
  exact ⟨fun h n a r x => h a x n r, fun h a x n r => h n a r x⟩

end Sub.S2532s10
