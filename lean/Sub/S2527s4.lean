import Mathlib
import Audit.A2527
import Audit.A2527s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2527s4

open Audit.A2527 Audit.A2527s4 PowerSeries Finset Filter Topology

-- Only derivatives at the origin are needed. No rearrangement of infinite sums.
private noncomputable def jet (f : ℝ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)

private theorem jetCoeff (f : ℝ → ℝ) (n : ℕ) :
    coeff n (jet f) = iteratedDeriv n f 0 / (n.factorial : ℝ) := coeff_mk _ _
private theorem jetEG (f : ℝ → ℝ) (n : ℕ) : eg (jet f) n = iteratedDeriv n f 0 := by
  rw [eg,jetCoeff,mul_div_cancel₀ _ (by positivity)]
private theorem jetZero (f : ℝ → ℝ) : constantCoeff (jet f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,jetCoeff]
  simp
private theorem jetEq {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext n
  rw [jetCoeff,jetCoeff,h.iteratedDeriv_eq n]
private theorem jetC (c : ℝ) : jet (fun _ => c) = C c := by
  ext n
  rw [jetCoeff,coeff_C,iteratedDeriv_const]
  split <;> simp_all
private theorem jetId : jet (fun t => t) = X := by
  ext n
  change coeff n (jet id) = _
  rw [jetCoeff,iteratedDeriv_id,coeff_X]
  by_cases h : n = 1
  · subst n; simp
  · simp [h,Ne.symm h]
private theorem jetMul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun t => f t * g t) = jet f * jet g := by
  ext n
  change coeff n (jet (f * g)) = _
  rw [jetCoeff,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,sum_div,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (jet f) * coeff j (jet g))]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [jetCoeff,jetCoeff,Nat.cast_choose ℝ hi']
  field_simp
private theorem jetSub {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun t => f t - g t) = jet f - jet g := by
  ext n
  change coeff n (jet (f - g)) = _
  rw [jetCoeff,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,map_sub,jetCoeff,jetCoeff,sub_div]

private theorem jetPow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    jet (fun t => f t ^ k) = jet f ^ k := by
  induction k with
  | zero => simp [jetC]
  | succ k ih =>
    simp only [pow_succ]
    rw [jetMul (hf.fun_pow k) hf,ih]

private theorem jetAdd {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun t => f t + g t) = jet f + jet g := by
  ext n
  change coeff n (jet (f + g)) = _
  rw [jetCoeff,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,map_add,jetCoeff,jetCoeff,add_div]

private theorem splitAt (f : ℝ → ℝ) (t : ℝ) : f t = f 0 + t * dslope f 0 t := by
  simpa [add_comm] using (eq_add_of_sub_eq' (by
    simpa using (sub_smul_dslope f 0 t).symm : f t - f 0 = t * dslope f 0 t))

private theorem jetSplit {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    jet f = C (f 0) + X * jet (dslope f 0) := by
  have he : f = (fun t => f 0 + t * dslope f 0 t) := funext (splitAt f)
  conv => lhs; rw [he]
  rw [jetAdd analyticAt_const ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul (hf.dslope 0)),
      jetMul (show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id) (hf.dslope 0),jetC,jetId]
-- Induction on the requested coefficient, since the inner series starts at degree one.
private theorem jetComp {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h0 : g 0 = 0) : jet (fun t => f (g t)) = (jet f).subst (jet g) := by
  have hz : constantCoeff (jet g) = 0 := (jetZero g).trans h0
  have hs := HasSubst.of_constantCoeff_zero' hz
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    have hd : AnalyticAt ℝ (dslope f 0) (g 0) := by rw [h0]; exact hf.dslope 0
    have hu : AnalyticAt ℝ (fun t => dslope f 0 (g t)) 0 := hd.comp hg
    have decomp : (fun t => f (g t)) = (fun t => f 0 + g t * dslope f 0 (g t)) :=
      funext (fun t => splitAt f (g t))
    rw [decomp,jetAdd analyticAt_const (hg.fun_mul hu),jetMul hg hu,jetC,jetSplit hf,
      subst_add hs,subst_mul hs,subst_C,subst_X hs,map_add,map_add]
    congr 1
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    change coeff i (jet g) * _ = coeff i (jet g) * _
    by_cases hi : i = 0
    · rw [hi,coeff_zero_eq_constantCoeff_apply,hz,zero_mul,zero_mul]
    · have : i + j = n := by simpa using hij
      exact congrArg (coeff i (jet g) * ·) (ih j (by omega) (hf.dslope _))
private noncomputable def bp (x t : ℝ) : ℝ := (1 + t) ^ x
private noncomputable def lp (a t : ℝ) : ℝ := (bp a t - 1) / a
private noncomputable def ep (a x t : ℝ) : ℝ := (1 + a * t) ^ (x / a)

private theorem analyticPower {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hp : 0 < f 0) (x : ℝ) :
    AnalyticAt ℝ (fun t => (f t) ^ x) 0 := by
  apply ((hf.log hp).fun_mul (show AnalyticAt ℝ (fun _ : ℝ => x) 0 from analyticAt_const)).rexp.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  exact (Real.rpow_def_of_pos ht x).symm

private theorem abp (x : ℝ) : AnalyticAt ℝ (bp x) 0 :=
  analyticPower (f := fun t : ℝ => 1 + t) (by fun_prop) (by norm_num) x
private theorem alp (a : ℝ) : AnalyticAt ℝ (lp a) 0 :=
  ((abp a).fun_sub analyticAt_const).div_const
private theorem aep (a x : ℝ) : AnalyticAt ℝ (ep a x) 0 :=
  analyticPower (f := fun t : ℝ => 1 + a * t) (by fun_prop) (by norm_num) (x/a)

private theorem fallBin (x : ℝ) (n : ℕ) :
    fallingFact x n = eg (binP x) n := by
  have h (k : ℕ) : fallingFact x k = (descPochhammer ℤ k).smeval x := by
    induction k with
    | zero => simp [fallingFact]
    | succ k ih =>
      rw [fallingFact,descPochhammer_succ_right,Polynomial.smeval_mul,ih]
      simp [Polynomial.smeval_sub,Polynomial.smeval_natCast]
  rw [h,Ring.descPochhammer_eq_factorial_smul_choose,eg,binP,binomialSeries_coeff]
  simp

private theorem jetBP (x : ℝ) : jet (bp x) = binP x := by
  have h (k : ℕ) : (descPochhammer ℝ k).eval x = fallingFact x k := by
    induction k with
    | zero => simp [fallingFact]
    | succ k ih => rw [fallingFact,descPochhammer_succ_right,Polynomial.eval_mul,ih]; simp
  ext k
  apply mul_left_cancel₀ (by positivity : (k.factorial : ℝ) ≠ 0)
  change eg _ _ = eg _ _
  rw [jetEG,← fallBin]
  unfold bp
  rw [iteratedDeriv_comp_const_add k (fun z : ℝ => z ^ x),iteratedDeriv_eq_iterate]
  simp only [add_zero,Real.iter_deriv_rpow_const,h,Real.one_rpow,mul_one]
private theorem jetDiv (c : ℝ) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    jet (fun t => f t / c) = C c⁻¹ * jet f := by
  have he : (fun t => f t / c) = fun t => c⁻¹ * f t := funext fun t => div_eq_inv_mul _ _
  rw [he,jetMul analyticAt_const hf,jetC]

private theorem jetLP (a : ℝ) : jet (lp a) = logD a := by
  unfold lp
  rw [jetDiv a ((abp a).fun_sub analyticAt_const),jetSub (abp a) analyticAt_const,jetC,jetBP,
    map_one,logD]
private theorem lp0 (a : ℝ) : lp a 0 = 0 := by simp [lp,bp]
private theorem jetEP (a x : ℝ) (ha : a ≠ 0) : jet (ep a x) = degE a x := by
  have he : (fun t => ep a x (lp a t)) =ᶠ[𝓝 0] bp x := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    have hp : 0 < 1 + t := by linarith
    unfold ep lp bp
    rw [mul_div_cancel₀ _ ha,add_sub_cancel,← Real.rpow_mul hp.le,mul_div_cancel₀ _ ha]
  have h1 := jetEq he
  rw [jetComp (aep a x) (alp a) (lp0 a),jetLP,jetBP] at h1
  rw [degE,deltaE,dite_eq_left ha,← h1,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (logZ a))
      (HasSubst.substInvOfIsUnit _ _),
    subst_substInvOfIsUnit_right _ (logZ _),X_subst]
private theorem jetInv {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 ≠ 0) :
    jet (fun t => (f t)⁻¹) = (jet f)⁻¹ := by
  have h1 : jet f * jet (fun t => (f t)⁻¹) = 1 := by
    rw [← jetMul hf (hf.fun_inv h0),← map_one (C (R := ℝ)),← jetC]
    apply jetEq
    filter_upwards [hf.continuousAt.eventually (eventually_ne_nhds h0)] with t ht
    exact mul_inv_cancel₀ ht
  have h2 := PowerSeries.mul_inv_cancel (jet f) (by rwa [jetZero])
  calc
    _ = (jet f * (jet f)⁻¹) * jet (fun t => (f t)⁻¹) := by rw [h2,one_mul]
    _ = _ := by rw [mul_comm (jet f),mul_assoc,h1,mul_one]

private theorem jetSlope (a : ℝ) : jet (dslope (lp a) 0) = dropX (logD a) := by
  have h := jetSplit (alp a)
  rw [jetLP,lp0,map_zero,zero_add] at h
  ext n
  rw [dropX,coeff_mk,h,coeff_succ_X_mul]
private theorem slopeZero (a : ℝ) (ha : a ≠ 0) : dslope (lp a) 0 0 = 1 := by
  rw [← jetZero (dslope (lp a) 0),jetSlope,← coeff_zero_eq_constantCoeff_apply,dropX,coeff_mk,logO a ha]
private theorem Bcoeff (a : ℝ) (ha : a ≠ 0) (n k : ℕ) :
    blam a n k = eg (littleB a 0 k) n := by
  have hf := (alp a).dslope 0
  have h0 : dslope (lp a) 0 0 ≠ 0 := by rw [slopeZero a ha]; exact one_ne_zero
  have h : (fun t => if t = 0 then (1:ℝ) else (t / lp a t)^k) =
      (fun t => (dslope (lp a) 0 t)⁻¹ ^ k) := by
    funext t
    by_cases ht : t = 0
    · subst t; rw [if_pos rfl,slopeZero a ha,inv_one,one_pow]
    · rw [if_neg ht,dslope_of_ne _ ht,slope_def_field,lp0,sub_zero,sub_zero,inv_div]
  change iteratedDeriv n (fun t => if t = 0 then (1:ℝ) else (t / lp a t)^k) 0 = _
  rw [h,← jetEG,jetPow (hf.fun_inv h0),jetInv hf h0,jetSlope,littleB,uD]
  simp [binP,binomialSeries_zero]
private theorem jetConn {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n k : ℕ) :
    iteratedDeriv n (fun t => f t ^ k / (k.factorial : ℝ)) 0 = conn (jet f) n k := by
  rw [← jetEG,jetDiv _ (hf.fun_pow _),jetPow hf,conn,eg,eg,coeff_C_mul,div_eq_inv_mul]
  ring

private theorem Scoeff (a : ℝ) (n k : ℕ) : S1lam a n k = conn (logD a) n k := by
  rw [← jetLP,← jetConn (alp a)]
  rfl

private theorem Tcoeff (a : ℝ) (ha : a ≠ 0) (n k : ℕ) :
    Tlam a n k = conn (midE a) n k := by
  rw [midE,← jetEP _ _ ha,← jetEP _ _ ha,← jetSub (aep _ _) (aep _ _),
    ← jetConn ((aep _ _).fun_sub (aep _ _))]
  have h1 : (1 : ℝ) / 2 / a = 1 / (2 * a) := by ring
  have h2 : (-1 : ℝ) / 2 / a = -1 / (2 * a) := by ring
  unfold ep Tlam
  rw [h1,h2]
theorem solution : Audit.A2527.claim_4 ↔ Audit.A2527s4.claim_1 := by
  constructor
  · intro h a n k ha
    simpa only [Tcoeff a ha,Scoeff,fallBin,Bcoeff a ha] using h a ha n k
  · intro h a ha n k
    simpa only [Tcoeff a ha,Scoeff,fallBin,Bcoeff a ha] using h a n k ha

end Sub.S2527s4
