import Audit.A9836
import Audit.A9836s1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10809

open Audit.A9836 Audit.A9836s1 Complex Set Filter Topology MeasureTheory
open scoped Real
variable {a r R : ℝ} {s : ℂ}

private theorem dg_eq (a : ℝ) (s : ℂ) : (a:ℂ)^s * dg a s = scaledD a s := by
  unfold dg scaledD dgamma param
  ring

private theorem expoLo (ht : 0 < r) (s : ℂ) :
    exp (sheet r (-π) * (s-1)) = -(r:ℂ)^(s-1) * exp (-I * π * s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne')]
  have e : sheet r (-π) * (s-1) = log (r:ℂ) * (s-1) + (-I * π * s) + π * I := by
    unfold sheet
    push_cast
    ring
  rw [e,exp_add,exp_add,exp_pi_mul_I]
  ring

private theorem expoHi (ht : 0 < r) (s : ℂ) :
    exp (sheet r π * (s-1)) = -(r:ℂ)^(s-1) * exp (I * π * s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne')]
  have e : sheet r π * (s-1) = log (r:ℂ) * (s-1) + (I * π * s) + -(π * I) := by
    unfold sheet
    ring
  rw [e,exp_add,exp_add,exp_neg_pi_mul_I]
  ring

private theorem expoArc (ht : 0 < r) (s : ℂ) (θ : ℝ) :
    exp (sheet r θ * (s-1)) * (r:ℂ) * exp ((θ:ℂ) * I) =
    (r:ℂ)^s * exp (I * s * (θ:ℂ)) := by
  have hr := ofReal_ne_zero.mpr ht.ne'
  rw [cpow_def_of_ne_zero hr, ← exp_add]
  have e : log (r:ℂ) * s + I * s * (θ:ℂ) =
      sheet r θ * (s-1) + log (r:ℂ) + (θ:ℂ)*I := by
    unfold sheet
    ring
  rw [e,exp_add,exp_add,exp_log hr]

private theorem dzRay (t : ℝ) : deriv negRay t = -1 := by
  have g : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  exact g.neg.deriv

private theorem dzCircle (r t : ℝ) :
    deriv (circleZ r) t = (r:ℂ) * (cexp ((t:ℂ)*I) * I) := by
  have g : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  unfold circleZ
  simpa only [one_mul] using (((g.mul_const I).cexp).const_mul (r:ℂ)).deriv

private theorem pathEq (a : ℝ) (s : ℂ) (hr : 0<r) (hR : 0<R) :
    contourH a s r R = pathNeg a s (R,r) := by
  unfold contourH contourSum pathNeg arcPart
  have pos {x y t : ℝ} (hx : 0<x) (hy : 0<y) (h : t ∈ uIcc x y) : 0<t :=
    (mem_uIcc.mp h).elim (fun g => hx.trans_le g.1) (fun g => hy.trans_le g.1)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply intervalIntegral.integral_congr
    intro t ht
    unfold pathForm edgeTerm
    rw [expoLo (pos hR hr ht),dzRay]
    simp only [negRay,param,sub_neg_eq_add]
    ring
  · apply intervalIntegral.integral_congr
    intro t _
    unfold pathForm arcTerm
    rw [dzCircle]
    unfold circleZ param
    have e := expoArc hr s t
    linear_combination I / ((1 - (r:ℂ)*exp ((t:ℂ)*I))^((a:ℂ)⁻¹)) * e
  · apply intervalIntegral.integral_congr
    intro t ht
    unfold pathForm edgeTerm
    rw [expoHi (pos hr hR ht),dzRay]
    simp only [negRay,param,sub_neg_eq_add]
    ring

private theorem smallArc (ha : 0<a) (hs : 0<s.re) :
    Tendsto (fun x => arcPart a x s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let D := (1/2:ℝ) ^ a⁻¹
  let B := Real.exp (|s.im| * π)
  have hD : 0 < D := by unfold D; positivity
  have h0 : Tendsto (fun x : ℝ => x ^ s.re) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hs.ne'] using
      ((Real.continuousAt_rpow_const 0 s.re (Or.inr hs.le)).continuousWithinAt (s:=Ioi 0)).tendsto
  have he : Tendsto (fun x : ℝ => (x ^ s.re * B / D) * |π - -π|)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,zero_div] using (((h0.mul_const B).div_const D).mul_const |π - -π|)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with r hr
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at ht
  have hT : |t| ≤ π := abs_le.mpr ⟨ht.1.le, ht.2⟩
  have ne : ‖(r:ℂ) * exp ((t:ℂ)*I)‖ = r := by
    simp [norm_exp,abs_of_pos hr.1]
  have lower : D ≤ ‖(1 - (r:ℂ)*exp ((t:ℂ)*I))^((a:ℂ)⁻¹)‖ := by
    rw [← ofReal_inv, norm_cpow_real]
    have h := norm_sub_norm_le (1:ℂ) ((r:ℂ)*exp ((t:ℂ)*I))
    rw [norm_one,ne] at h
    exact Real.rpow_le_rpow (by norm_num) (by linarith [hr.2]) (by positivity)
  have upper : ‖exp (I*s*(t:ℂ))‖ ≤ B := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul,
      one_mul, zero_sub]
    exact le_trans (le_abs_self _) (by rw [abs_mul,abs_neg];gcongr)
  unfold arcTerm
  rw [norm_div,norm_mul,norm_mul,norm_I,one_mul,norm_cpow_eq_rpow_re_of_pos hr.1]
  have pr := hr.1
  exact div_le_div₀ (by unfold B; positivity) (mul_le_mul_of_nonneg_left upper (by positivity)) hD lower

private theorem scaledDiff (ha : good a) (hs : stripG a s) :
    DifferentiableAt ℂ (scaledD a) s := by
  have g {z : ℂ} (h : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
    apply differentiableAt_Gamma
    intro m he
    rw [he] at h
    simp only [neg_re,natCast_re] at h
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ : 0 < (param a - s).re := by
    rw [param,← ofReal_inv,sub_re,ofReal_re]
    exact sub_pos.mpr hs.2
  have d := (g h₁).comp s (differentiableAt_const (param a) |>.sub differentiableAt_id)
  have he : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.1.ne'
  exact (differentiableAt_id.const_cpow (Or.inl he)).mul
    (((differentiableAt_id.neg.const_cpow (Or.inl he)).mul ((g hs.1).mul d)).div_const _)

private theorem jumpD (s : ℂ) :
    HasDerivAt jumpSin (2 * I * (cos (π*s) * (π:ℂ))) s := by
  have e := (hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id' s).const_mul (π:ℂ))
  unfold jumpSin
  simpa only [Function.comp_def,mul_one] using e.const_mul (2*I)

private theorem simpleZero (hz : sin (π*s)=0) : deriv jumpSin s ≠ 0 := by
  have hc : cos (π*s) ≠ 0 := by
    intro he
    have := cos_sq_add_sin_sq (π*s)
    simp [hz,he] at this
  rw [(jumpD s).deriv]
  exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (mul_ne_zero hc (ofReal_ne_zero.mpr Real.pi_pos.ne'))

private theorem openStrip (hs : stripG a s) : ∀ᶠ z in 𝓝 s, stripG a z :=
  (continuous_re.continuousAt.tendsto.eventually (Ioo_mem_nhds hs.1 hs.2))

private theorem nearOrdinary (hs : stripG a s) :
    ∀ᶠ z in 𝓝[≠] s, stripG a z ∧ sin (π*z) ≠ 0 := by
  apply (Eventually.filter_mono nhdsWithin_le_nhds (openStrip hs)).and
  by_cases hz : sin (π*s)=0
  · have h := (jumpD s).differentiableAt.hasDerivAt.eventually_ne
      (c:=0) (simpleZero hz)
    exact h.mono fun z he e => he (by simp [jumpSin,e])
  · have c : Continuous (fun z : ℂ => sin (π*z)) := by fun_prop
    exact (c.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds

private theorem extendRatio (ha : good a) {V : ℂ → ℂ}
    (hv : ∀ z, stripG a z → V z = jumpSin z * scaledD a z)
    (hs : stripG a s) :
    scaledD a s = (if sin (π*s)=0 then deriv V s / deriv jumpSin s
                    else 1 / jumpSin s * V s) ∧
    (sin (π*s)=0 → V s = 0 ∧ deriv jumpSin s ≠ 0) ∧
    Tendsto (fun z => 1 / jumpSin z * V z) (𝓝[≠] s) (𝓝 (scaledD a s)) := by
  have normal (z) (h : stripG a z) (he : sin (π*z) ≠ 0) :
      scaledD a z = 1 / jumpSin z * V z := by
    have nz : jumpSin z ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) he
    rw [hv z h, ← mul_assoc,one_div,inv_mul_cancel₀ nz,one_mul]
  refine ⟨?_, ?_, ?_⟩
  · split
    · rename_i hz
      have eq : V =ᶠ[𝓝 s] fun z => jumpSin z * scaledD a z :=
        (openStrip hs).mono fun z f => hv z f
      rw [eq.deriv_eq,deriv_fun_mul (jumpD s).differentiableAt (scaledDiff ha hs)]
      rw [eq_div_iff (simpleZero hz)]
      have hz' : jumpSin s = 0 := by simp [jumpSin,hz]
      rw [hz',zero_mul,add_zero,mul_comm]
    · exact normal s hs ‹_›
  · intro hz
    exact ⟨by rw [hv s hs]; simp [jumpSin,hz],simpleZero hz⟩
  · apply (scaledDiff ha hs).continuousAt.continuousWithinAt.tendsto.congr'
    exact (nearOrdinary hs).mono fun z h => normal z h.1 h.2

private theorem rayCancel (a : ℝ) (hz : sin (π*s) = 0) (x : ℝ × ℝ) :
    pathNeg a s x = arcPart a x.2 s := by
  have he : exp (-I*π*s) = exp (I*π*s) := by
    rw [show -I*π*s = -(π*s)*I by ring,show I*π*s = π*s*I by ring]
    unfold Complex.sin at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right two_ne_zero)).resolve_right I_ne_zero)
  unfold pathNeg
  rw [he, intervalIntegral.integral_symm (a:=x.2) (b:=x.1)]
  abel


private theorem turn (g : ℝ × ℝ → ℂ) (l m : Filter ℝ) (w : ℂ) :
    Tendsto (fun p => g (p.2,p.1)) (l ×ˢ m) (𝓝 w) ↔ Tendsto g (m ×ˢ l) (𝓝 w) := by
  have h : Tendsto (fun p : ℝ × ℝ => (p.2,p.1)) (l ×ˢ m) (m ×ˢ l) :=
    tendsto_snd.prodMk tendsto_fst
  have k : Tendsto (fun p : ℝ × ℝ => (p.2,p.1)) (m ×ˢ l) (l ×ˢ m) :=
    tendsto_snd.prodMk tendsto_fst
  exact ⟨fun q => q.comp k,fun q => q.comp h⟩

private theorem pathTend (a : ℝ) (s w : ℂ) :
    isHankel a s w ↔ Tendsto (pathNeg a s) (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 w) := by
  have e : (fun p : ℝ × ℝ => contourH a s p.1 p.2) =ᶠ[hCuts] fun p => pathNeg a s (p.2,p.1) := by
    unfold hCuts
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)),
      tendsto_snd.eventually (eventually_gt_atTop (0:ℝ))] with p hp hq
    exact pathEq a s hp hq
  unfold isHankel
  rw [tendsto_congr' e]
  exact turn (pathNeg a s) _ _ w

private theorem zeroPath (ha : good a) (hs : stripG a s) (hz : sin (π*s)=0) :
    isHankel a s 0 := by
  apply (pathTend _ _ _).mpr
  have h : Tendsto (fun p : ℝ × ℝ => arcPart a p.2 s)
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 0) := (smallArc ha.1 hs.1).comp tendsto_snd
  have e : pathNeg a s = fun p => arcPart a p.2 s := funext (rayCancel a hz)
  rw [e]
  exact h

private theorem pickLevel {x : ℝ} (hx : 0 < x) (hx' : x < a⁻¹)
    (ih : ∀ z, stripG a z → sin (π*z) ≠ 0 →
      IntegrableOn (edgeTerm a z) (Ioi 0) volume) :
    ∃ z : ℂ, z.re = x ∧ IntegrableOn (edgeTerm a z) (Ioi 0) volume := by
  let z := (x:ℂ)+I
  have ez : z.re=x := by simp [z]
  refine ⟨z,ez,ih z (by unfold stripG; rw [ez]; exact ⟨hx,hx'⟩) ?_⟩
  intro h
  obtain ⟨k,he⟩ := sin_eq_zero_iff.mp h
  have g := congrArg im he
  simp [z, mul_im, Real.pi_pos.ne'] at g

private theorem ordinaryInt
    (ih : ∀ z, stripG a z → sin (π*z) ≠ 0 →
      IntegrableOn (edgeTerm a z) (Ioi 0) volume ∧
      scaledD a z = ∫ t in Ioi (0:ℝ), edgeTerm a z t)
    (ha : good a) (hs : stripG a s) :
    IntegrableOn (edgeTerm a s) (Ioi 0) volume ∧
      scaledD a s = ∫ t in Ioi (0:ℝ), edgeTerm a s t := by
  have ii := fun z hz h => (ih z hz h).1
  obtain ⟨u,hu,iu⟩ := pickLevel (x:=s.re/2) (by linarith [hs.1]) (by linarith [hs.1,hs.2]) ii
  obtain ⟨v,hv,iv⟩ := pickLevel (x:=(s.re+a⁻¹)/2) (by linarith [hs.1,hs.2]) (by linarith [hs.2]) ii
  have su : u.re < s.re := by linarith [hs.1]
  have sv : s.re < v.re := by linarith [hs.2]
  let B (t : ℝ) := ‖edgeTerm a u t‖ + ‖edgeTerm a v t‖
  have ib : Integrable B (volume.restrict (Ioi 0)) := iu.norm.add iv.norm
  have dominate (z : ℂ) (hz : z.re ∈ Ioo u.re v.re) :
      ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖edgeTerm a z t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    unfold B
    have key (x : ℂ) : ‖edgeTerm a x t‖ =
        t^(x.re-1)/‖(1+(t:ℂ))^((a:ℂ)⁻¹)‖ := by
      rw [edgeTerm,norm_div,norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re]
    by_cases ht' : t ≤ 1
    · apply le_trans _ (le_add_of_nonneg_right (norm_nonneg _))
      rw [key,key]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht'
        (by linarith [hz.1])) (norm_nonneg _)
    · apply le_trans _ (le_add_of_nonneg_left (norm_nonneg _))
      rw [key,key]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht')
        (by linarith [hz.2])) (norm_nonneg _)
  have measurableE (z : ℂ) : AEStronglyMeasurable (edgeTerm a z) (volume.restrict (Ioi 0)) := by
    unfold edgeTerm
    apply Measurable.aestronglyMeasurable
    fun_prop
  refine ⟨ib.mono' (measurableE _) (dominate s ⟨su,sv⟩),?_⟩
  have ev : ∀ᶠ z in 𝓝[≠] s, z.re ∈ Ioo u.re v.re :=
    (continuous_re.continuousAt.tendsto.eventually (Ioo_mem_nhds su sv)).filter_mono nhdsWithin_le_nhds
  have lim : Tendsto (fun z => ∫ t in Ioi (0:ℝ), edgeTerm a z t)
      (𝓝[≠] s) (𝓝 (∫ t in Ioi (0:ℝ), edgeTerm a s t)) := by
    apply tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall measurableE)
      (ev.mono dominate) ib
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have nz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (show 0 < t from ht).ne'
    have cx : ContinuousAt (fun z => edgeTerm a z t) s :=
      ((continuousAt_const_cpow nz).comp (continuousAt_id.sub continuousAt_const)).div_const _
    exact cx.continuousWithinAt.tendsto
  apply tendsto_nhds_unique _ lim
  apply (scaledDiff ha hs).continuousAt.continuousWithinAt.tendsto.congr'
  exact (nearOrdinary hs).mono (fun z he => (ih z he.1 he.2).2)

private theorem transferred (h : Audit.A9836s1.claim_1) (ha : good a) (hs : stripG a s) :
    isHankel a s (hValue a s) ∧ hValue a s = jumpSin s * scaledD a s := by
  let _ : NeBot hCuts := by unfold hCuts; infer_instance
  have hu (w : ℂ) (hw : isHankel a s w) : hValue a s = w := hw.limUnder_eq
  by_cases hz : sin (π*s)=0
  · have h0 := zeroPath ha hs hz
    rw [hu 0 h0]
    exact ⟨h0,by simp [jumpSin,hz]⟩
  · obtain ⟨_,_,w,hw,e⟩ := h a s ha.1 ha.2 hs.1 hs.2 hz
    have H := (pathTend a s w).mpr hw
    have eq : scaledD a s = w / jumpSin s := (dg_eq a s).symm.trans e
    have nz : jumpSin s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hz
    rw [hu w H,eq,mul_div_cancel₀ _ nz]
    exact ⟨H,rfl⟩

theorem solution : Audit.A9836.claim_1 ↔ Audit.A9836s1.claim_1 := by
  constructor
  · intro h a s ha ha' hs hs' hz
    obtain ⟨hi,ht,he,hv,_⟩ := h a ⟨ha,ha'⟩ s ⟨hs,hs'⟩
    rw [ite_eq_right hz] at hv
    refine ⟨hi,(dg_eq a s).trans he,_,(pathTend _ _ _).mp ht,?_⟩
    rw [dg_eq,hv,one_div,div_eq_inv_mul]
    rfl
  · intro h a ha s hs
    have ih (z : ℂ) (hz : stripG a z) (he : sin (π*z) ≠ 0) :
        IntegrableOn (edgeTerm a z) (Ioi 0) volume ∧
        scaledD a z = ∫ t in Ioi (0:ℝ), edgeTerm a z t := by
      obtain ⟨hi,eq,_⟩ := h a z ha.1 ha.2 hz.1 hz.2 he
      exact ⟨hi,(dg_eq a z).symm.trans eq⟩
    obtain ⟨ia,eq⟩ := ordinaryInt ih ha hs
    exact ⟨ia,(transferred h ha hs).1,eq, extendRatio ha (V:=hValue a)
      (fun z hz => (transferred h ha hz).2) hs⟩

end Sub.S10809
