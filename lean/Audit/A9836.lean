import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9836

open Filter MeasureTheory Set Complex
open scoped Topology Real

def good (l : ℝ) : Prop := 0 < l ∧ l < 1

noncomputable def param (l : ℝ) : ℂ := (l : ℂ)⁻¹

def stripG (l : ℝ) (s : ℂ) : Prop := 0 < s.re ∧ s.re < l⁻¹

def regG (s : ℂ) : Prop := ∀ k : ℕ, s ≠ -(k:ℂ)

def regD (l : ℝ) (s : ℂ) : Prop := regG s ∧ regG (param l - s)

noncomputable def dgamma (l : ℝ) (s : ℂ) : ℂ :=
  (l:ℂ)^(-s) * (Gamma s * Gamma (param l - s)) / Gamma (param l)

noncomputable def dkernel (l : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (1+(l:ℂ)*t)^(-param l) * (t:ℂ)^(s-1)

noncomputable def dint (l : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), dkernel l s t

noncomputable def bkernel (s t : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) / (1+(u:ℂ))^(s+t)

theorem p_re (l : ℝ) : (param l).re = l⁻¹ := by
  rw [param, ← ofReal_inv, ofReal_re]

theorem par_pos {l : ℝ} (hl : 0 < l) : 0 < (param l).re := by rw [p_re]; positivity

theorem par_gamma_ne {l : ℝ} (hl : 0 < l) : Gamma (param l) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (par_pos hl)

theorem re_reg {z : ℂ} (hz : 0 < z.re) : regG z := by
  intro n he
  rw [he, neg_re, natCast_re] at hz
  exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hz

theorem reg_ne {z : ℂ} (hz : regG z) : z ≠ 0 := by simpa using hz 0

theorem strip_reg {l : ℝ} {s : ℂ} (hs : stripG l s) : regD l s :=
  ⟨re_reg hs.1, re_reg (by rw [sub_re, p_re]; exact sub_pos.mpr hs.2)⟩

noncomputable def frac (x : ℝ) := x/(1+x)

theorem frac_domain : frac '' Ioi 0 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0 < x at hx
    change 0 < x/(1+x) ∧ x/(1+x) < 1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  · rintro ⟨h0,h1⟩
    have hy : 0 < 1-y := by linarith
    refine ⟨y/(1-y), div_pos h0 hy, ?_⟩
    unfold frac
    have hp : 0 < 1+y/(1-y) := by positivity
    field_simp
    ring

theorem frac_inj : Set.InjOn frac (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  unfold frac at h
  have := (div_eq_div_iff (by positivity : (1+x) ≠ 0) (by positivity : (1+y) ≠ 0)).mp h
  linarith

theorem frac_deriv (x : ℝ) (hx : x ∈ Ioi 0) :
    HasDerivWithinAt frac (1/(1+x)^2) (Ioi 0) x := by
  change 0 < x at hx
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) (by dsimp; positivity)
  convert h.hasDerivWithinAt using 1
  <;> first | rfl | simp

noncomputable def bunit (s t : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) * (1-(u:ℂ))^(t-1)

theorem frac_identity (s t : ℂ) :
    Set.EqOn (fun x : ℝ => |1/(1+x)^2| • bunit s t (frac x)) (bkernel s t) (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  have hpos : 0 < 1+x := by positivity
  have hne : ((1+x:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hnum : (1:ℂ) - (↑(frac x) : ℂ) = (↑(1:ℝ):ℂ) / ((1+x:ℝ):ℂ) := by
    rw [frac, ofReal_div]
    field_simp
    push_cast
    ring
  dsimp only
  rw [real_smul, abs_of_pos (by positivity), bunit, hnum, frac, ofReal_div, ofReal_div,
    ofReal_pow, div_cpow_ofReal_nonneg hx.le hpos.le,
    div_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 1) hpos.le, ofReal_one, one_cpow]
  unfold bkernel
  rw [show 1+(x:ℂ) = ((1+x:ℝ):ℂ) by push_cast; rfl,
    cpow_sub _ _ hne, cpow_sub _ _ hne, cpow_add _ _ hne, cpow_one]
  have hs : ((1+x:ℝ):ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hne)
  have ht : ((1+x:ℝ):ℂ)^t ≠ 0 := cpow_ne_zero_iff.mpr (.inl hne)
  field_simp

theorem beta_subst (s t : ℂ) (hs : 0 < s.re) (ht : 0 < t.re) :
    IntegrableOn (bkernel s t) (Ioi 0) volume ∧
    betaIntegral s t = ∫ u in Ioi (0:ℝ), bkernel s t u := by
  have hint : IntegrableOn (bunit s t) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (betaIntegral_convergent hs ht)
  rw [← frac_domain, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi frac_deriv frac_inj] at hint
  refine ⟨hint.congr_fun (frac_identity s t) measurableSet_Ioi, ?_⟩
  rw [betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← frac_domain,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi frac_deriv frac_inj]
  exact setIntegral_congr_fun measurableSet_Ioi (frac_identity s t)

theorem change_dkernel {l : ℝ} (hl : 0 < l) (s : ℂ) :
    Set.EqOn (dkernel l s) (fun t =>
      (l:ℂ)^(1-s) * bkernel s (param l - s) (l*t)) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hn := ofReal_ne_zero.mpr hl.ne'
  dsimp only [dkernel,bkernel]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hl.le ht.le, add_sub_cancel, cpow_neg]
  rw [show (1:ℂ)-s = -(s-1) by ring, cpow_neg]
  have h1 : (l:ℂ)^(s-1) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
  rw [div_eq_mul_inv, ← mul_assoc _ _ (_ ^ _ )⁻¹, ← mul_assoc, inv_mul_cancel₀ h1,
    one_mul, mul_comm]

theorem scale_identity {l : ℝ} (hl : 0 < l) (s : ℂ) :
    (l:ℂ)^(1-s) * (↑(l⁻¹):ℂ) = (l:ℂ)^(-s) := by
  have hn := ofReal_ne_zero.mpr hl.ne'
  rw [ofReal_inv, sub_eq_add_neg, add_comm, cpow_add _ _ hn, cpow_one,
    mul_assoc, mul_inv_cancel₀ hn, mul_one]

theorem dint_beta {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    IntegrableOn (dkernel l s) (Ioi 0) volume ∧
    dint l s = (l:ℂ)^(-s) * betaIntegral s (param l - s) := by
  have hu : 0 < (param l - s).re := by rw [sub_re, p_re]; exact sub_pos.mpr hs.2
  obtain ⟨hint,hb⟩ := beta_subst _ _ hs.1 hu
  have hh := (integrableOn_Ioi_comp_mul_left_iff (bkernel s (param l - s)) 0 hl).mpr
    (by simpa using hint)
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hh ((l:ℂ)^(1-s)))
    (change_dkernel hl s).symm measurableSet_Ioi, ?_⟩
  rw [dint, setIntegral_congr_fun measurableSet_Ioi (change_dkernel hl s), integral_const_mul,
    integral_comp_mul_left_Ioi (bkernel s (param l - s)) 0 hl, mul_zero, real_smul,
    ← mul_assoc, scale_identity hl, hb]

theorem dint_dgamma {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    dint l s = dgamma l s := by
  have ht : 0 < (param l-s).re := by rw [sub_re,p_re]; exact sub_pos.mpr hs.2
  rw [(dint_beta hl hs).2, betaIntegral_eq_Gamma_mul_div s _ hs.1 ht, add_sub_cancel,
    dgamma, ← mul_div_assoc]

noncomputable def hankelKernel (l : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) / (1+(u:ℂ))^(param l)

theorem scaled_integral {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    IntegrableOn (hankelKernel l s) (Ioi 0) volume ∧
    (l:ℂ)^s * dgamma l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) := by
  have ht : 0 < (param l-s).re := by rw [sub_re,p_re]; exact sub_pos.mpr hs.2
  have h := beta_subst _ _ hs.1 ht
  have heq : bkernel s (param l - s) = hankelKernel l s := by
    funext u
    rw [bkernel, hankelKernel, add_sub_cancel]
  rw [heq] at h
  have hn : (l:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.ne'))
  refine ⟨h.1, ?_⟩
  rw [← dint_dgamma hl hs, (dint_beta hl hs).2, cpow_neg, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul, h.2]

theorem gamma_analytic {s : ℂ} (hs : regG s) : AnalyticAt ℂ Gamma s :=
  (Meromorphic.Gamma s).analyticAt (differentiableAt_Gamma s hs).continuousAt

theorem power_analytic {l : ℝ} (hl : 0 < l) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (l:ℂ)^(-z)) s :=
  analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.mpr hl)

theorem refl_analytic (a s : ℂ) : AnalyticAt ℂ (fun z => a-z) s :=
  analyticAt_const.sub analyticAt_id

theorem ana_d {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : regD l s) :
    AnalyticAt ℂ (dgamma l) s := by
  have hg : AnalyticAt ℂ (fun z => Gamma (param l-z)) s :=
    (gamma_analytic hs.2).comp (refl_analytic _ _)
  exact ((power_analytic hl s).mul ((gamma_analytic hs.1).mul hg)).div
    (analyticAt_const (v := Gamma (param l))) (par_gamma_ne hl)

noncomputable def negRay (u : ℝ) : ℂ := -(u:ℂ)

noncomputable def circleZ (r θ : ℝ) : ℂ := (r:ℂ) * cexp ((θ:ℂ)*I)

noncomputable def sheet (r θ : ℝ) : ℂ := log (r:ℂ)+(θ:ℂ)*I

noncomputable def pathForm (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  cexp (L u * (s-1)) / (1-z u)^(param l) * deriv z u

noncomputable def rotatedForm (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  cexp (L u * (s-1)) / (1+(-z u))^(param l) * deriv (fun t => -z t) u

noncomputable def contourSum (F : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ) (r R : ℝ) :=
  (∫ u in R..r, F negRay (fun t => sheet t (-π)) u) +
  (∫ θ in -π..π, F (circleZ r) (sheet r) θ) +
  (∫ u in r..R, F negRay (fun t => sheet t π) u)

noncomputable def contourH (l : ℝ) (s : ℂ) := contourSum (pathForm l s)

noncomputable def contourP (l : ℝ) (s : ℂ) := contourSum (rotatedForm l s)

noncomputable def arcIntegrand (l : ℝ) (s : ℂ) (r θ : ℝ) : ℂ :=
  I * (r:ℂ)^s * cexp (I*s*θ) / (1-circleZ r θ)^(param l)

noncomputable def smallArc (l : ℝ) (s : ℂ) (r : ℝ) :=
  ∫ θ in -π..π, arcIntegrand l s r θ

noncomputable def sheetRay (l : ℝ) (s : ℂ) (θ u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) * cexp (I*θ*s) / (1+(u:ℂ))^(param l)

noncomputable def threePieces (l : ℝ) (s : ℂ) (r R ρ : ℝ) :=
  (∫ u in R..r, sheetRay l s (-π) u) + smallArc l s ρ +
  (∫ u in r..R, sheetRay l s π u)

theorem ray_deriv (u : ℝ) : HasDerivAt negRay (-1) u := by
  have h := (hasDerivAt_id' u).ofReal_comp.neg
  rw [ofReal_one] at h
  exact h

theorem arc_deriv (r θ : ℝ) : HasDerivAt (circleZ r) (circleZ r θ * I) θ := by
  have h := (((hasDerivAt_id' θ).ofReal_comp.mul_const I).cexp.const_mul (r:ℂ))
  rw [ofReal_one,one_mul,← mul_assoc] at h
  exact h

theorem exp_sheet {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    cexp (sheet r θ) = circleZ r θ := by
  rw [sheet,Complex.exp_add,Complex.exp_log (ofReal_ne_zero.mpr hr.ne'),circleZ]

theorem sheet_ends {θ : ℝ} (hθ : θ = -π ∨ θ = π) : cexp ((θ:ℂ)*I) = -1 := by
  rcases hθ with rfl | rfl
  · rw [ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I]
  exact Complex.exp_pi_mul_I

theorem ray_pull (l : ℝ) (s : ℂ) {u θ : ℝ} (hu : 0 < u) (hθ : θ = -π ∨ θ = π) :
    pathForm l s negRay (fun t => sheet t θ) u = sheetRay l s θ u := by
  rw [pathForm,(ray_deriv u).deriv,sheetRay,negRay,sub_neg_eq_add,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), sheet,add_mul, Complex.exp_add,
    show (θ:ℂ)*I*(s-1) = I*θ*s - θ*I by ring, Complex.exp_sub, sheet_ends hθ]
  ring

theorem arc_pull (l : ℝ) (s : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    pathForm l s (circleZ r) (sheet r) θ = arcIntegrand l s r θ := by
  rw [pathForm,(arc_deriv r θ).deriv,arcIntegrand, ← exp_sheet hr,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne')]
  rw [← mul_assoc, div_mul_eq_mul_div, ← Complex.exp_add,
    show sheet r θ*(s-1)+sheet r θ = log (r:ℂ)*s + I*s*θ by unfold sheet;ring,
    Complex.exp_add]
  ring

theorem contour_rotation (l : ℝ) (s : ℂ) (r R : ℝ) :
    contourP l s r R = -contourH l s r R := by
  unfold contourP contourH contourSum rotatedForm pathForm
  simp only [deriv.fun_neg,mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg]
  ring

theorem contour_formula (l : ℝ) (s : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    contourH l s r R = threePieces l s r R r := by
  have hu : ∀ u ∈ uIcc r R, 0 < u := by
    rw [uIcc_of_le hrR.le]
    exact fun u h => hr.trans_le h.1
  unfold contourH contourSum threePieces smallArc
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply intervalIntegral.integral_congr
    rw [uIcc_comm]
    exact fun u h => ray_pull l s (hu u h) (Or.inl rfl)
  · exact intervalIntegral.integral_congr fun θ _ => arc_pull l s hr θ
  exact intervalIntegral.integral_congr fun u h => ray_pull l s (hu u h) (Or.inr rfl)

noncomputable def arcUnit (l : ℝ) (s : ℂ) (r θ : ℝ) :=
  I * cexp (I*s*θ) / (1-circleZ r θ)^(param l)

noncomputable def arcMoment (l : ℝ) (s : ℂ) (r : ℝ) :=
  ∫ θ in -π..π, arcUnit l s r θ

theorem norm_circleZ (r θ : ℝ) : ‖circleZ r θ‖ = |r| := by
  rw [circleZ,norm_mul,norm_exp_ofReal_mul_I, mul_one, norm_real,Real.norm_eq_abs]

theorem disk_slit {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 1-circleZ r θ ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re,one_re,sub_pos]
  exact (re_le_norm _).trans_lt (by rwa [norm_circleZ])

theorem unit_cont {X : Type} [TopologicalSpace X] (l : ℝ) (s : ℂ) {r t : X → ℝ}
    (hr : Continuous r) (ht : Continuous t) (h : ∀ x, |r x| < 1) :
    Continuous (fun x => arcUnit l s (r x) (t x)) := by
  have hz : Continuous (fun x => 1-circleZ (r x) (t x)) := by unfold circleZ;fun_prop
  have hw : Continuous (fun x => (1-circleZ (r x) (t x))^(param l)) :=
    hz.cpow continuous_const (fun x => disk_slit (h x) _)
  have hn : ∀ x, (1-circleZ (r x) (t x))^(param l) ≠ 0 :=
    fun x => cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (disk_slit (h x) _)))
  exact Continuous.div (f := fun x => I*cexp (I*s*t x)) (by fun_prop) hw hn

theorem arc_eq (l : ℝ) (s : ℂ) (r θ : ℝ) :
    arcIntegrand l s r θ = (r:ℂ)^s * arcUnit l s r θ := by
  unfold arcIntegrand arcUnit
  ring

theorem arc_split (l : ℝ) (s : ℂ) (r : ℝ) :
    smallArc l s r = (r:ℂ)^s * arcMoment l s r := by
  unfold smallArc arcMoment
  simp_rw [arc_eq]
  rw [intervalIntegral.integral_const_mul]

theorem arc_moment_cont (l : ℝ) (s : ℂ) : ContinuousAt (arcMoment l s) 0 := by
  let c : ℝ → ℝ := fun r => min (1/2) (max (-1/2) r)
  have hc : Continuous c := by unfold c;fun_prop
  have hb : ∀ r, |c r| < 1 := by
    intro r
    rw [abs_lt]
    unfold c
    constructor
    · exact lt_min (by norm_num) (lt_max_of_lt_left (by norm_num))
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h : Continuous (Function.uncurry (fun r => arcUnit l s (c r))) :=
    unit_cont l s (r := fun p : ℝ × ℝ => c p.1) (t := Prod.snd)
      (hc.comp continuous_fst) continuous_snd (fun p => hb p.1)
  have hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h (-π) π
  apply hh.continuousAt.congr
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1/2:ℝ)<0) (by norm_num : (0:ℝ)<1/2)] with r hr
  simp only [c, max_eq_right hr.1.le, min_eq_right hr.2.le,arcMoment]

theorem small_arc_zero (l : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (smallArc l s) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hx : Tendsto (fun r : ℝ => (r:ℂ)^s) (𝓝[>] 0) (𝓝 ((0:ℂ)^s)) :=
    (continuousAt_cpow_zero_of_re_pos hs).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have hu := hx.mul ((arc_moment_cont l s).tendsto.mono_left nhdsWithin_le_nhds)
  rw [Complex.zero_cpow (reg_ne (re_reg hs)),zero_mul] at hu
  exact hu.congr' (Eventually.of_forall (fun r => (arc_split l s r).symm))

theorem ray_form (l : ℝ) (s : ℂ) (θ : ℝ) :
    sheetRay l s θ = fun u => cexp (I*θ*s) * hankelKernel l s u := by
  funext u
  rw [sheetRay,hankelKernel,mul_comm,mul_div_assoc]

theorem pos_interval {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hf.mono_set (fun _ hu => lt_of_le_of_lt ha hu.1))

def hCuts : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ atTop

def isHankel (l : ℝ) (s H : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => contourH l s p.1 p.2) hCuts (𝓝 H)

def isRotated (l : ℝ) (s H : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => contourP l s p.1 p.2) hCuts (𝓝 H)

noncomputable def jumpSin (s : ℂ) := 2*I*sin ((π:ℂ)*s)

noncomputable def scaledD (l : ℝ) (s : ℂ) := (l:ℂ)^s * dgamma l s

theorem h_cuts_small : Tendsto Prod.fst hCuts (𝓝[>] (0:ℝ)) := tendsto_fst

theorem h_cuts_large : Tendsto Prod.snd hCuts atTop := tendsto_snd

theorem valid_cuts : ∀ᶠ p in hCuts, 0 < p.1 ∧ p.1 < 1 ∧ p.1 < p.2 := by
  filter_upwards [h_cuts_small.eventually (Ioo_mem_nhdsGT zero_lt_one),
    h_cuts_large.eventually (eventually_gt_atTop 1)] with p hr hR
  exact ⟨hr.1,hr.2,lt_trans hr.2 hR⟩

theorem jump_formula (s : ℂ) :
    cexp (I*(π:ℂ)*s)-cexp (I*((-π:ℝ):ℂ)*s) = jumpSin s := by
  rw [jumpSin,Complex.sin,ofReal_neg,
    show I*(π:ℂ)*s = (π:ℂ)*s*I by ring,show I* -(π:ℂ)*s = -((π:ℂ)*s)*I by ring]
  generalize cexp (-((π:ℂ)*s)*I) = a
  generalize cexp ((π:ℂ)*s*I) = b
  linear_combination (b-a)*I_mul_I

theorem contour_expand (l : ℝ) (s : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    contourH l s r R =
      jumpSin s * (∫ u in r..R, hankelKernel l s u) + smallArc l s r := by
  rw [contour_formula _ _ hr hrR,threePieces,ray_form,ray_form,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_symm r R,← jump_formula]
  ring

theorem ray_small {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun r => ∫ u in (0:ℝ)..r, f u) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntervalIntegrable f volume (min 0 0) (max 0 1) := by
    simpa using pos_interval hf le_rfl zero_le_one
  have hc := intervalIntegral.continuousWithinAt_primitive
    (b₁ := 0) (b₂ := 1) (b₀ := 0) (measure_singleton _) hi
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    exact ⟨hx.1.le,hx.2⟩
  have h := hc.tendsto.comp ht
  simpa only [intervalIntegral.integral_same,Function.comp_id] using h

theorem ray_cut {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2, hankelKernel l s u)
      hCuts (𝓝 (scaledD l s)) := by
  obtain ⟨hi,he⟩ := scaled_integral hl hs
  let _ : hCuts.IsCountablyGenerated := by unfold hCuts; infer_instance
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi h_cuts_large).sub
    ((ray_small hi).comp h_cuts_small)
  rw [sub_zero,← he] at h
  apply h.congr'
  filter_upwards [valid_cuts] with p hp
  exact intervalIntegral.integral_interval_sub_left
    (pos_interval hi le_rfl (hp.1.trans hp.2.2).le) (pos_interval hi le_rfl hp.1.le)

theorem hankel_limit {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    isHankel l s (jumpSin s * scaledD l s) := by
  have h := ((ray_cut hl hs).const_mul (jumpSin s)).add
    ((small_arc_zero l hs.1).comp h_cuts_small)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [valid_cuts] with p hp
  exact (contour_expand l s hp.1 hp.2.2).symm

theorem rotated_limit {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    isRotated l s (-(jumpSin s * scaledD l s)) := by
  have h := hankel_limit hl hs
  unfold isHankel at h
  exact h.neg.congr' (Eventually.of_forall fun p => (contour_rotation _ _ _ _).symm)

noncomputable def hValue (l : ℝ) (s : ℂ) :=
  limUnder hCuts (fun p : ℝ × ℝ => contourH l s p.1 p.2)

noncomputable def pValue (l : ℝ) (s : ℂ) :=
  limUnder hCuts (fun p : ℝ × ℝ => contourP l s p.1 p.2)

theorem values_on_strip {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    isHankel l s (hValue l s) ∧ isRotated l s (pValue l s) ∧
    hValue l s = jumpSin s * scaledD l s ∧ pValue l s = -hValue l s := by
  let _ : hCuts.NeBot := by unfold hCuts;infer_instance
  have h := hankel_limit hl hs
  have h' := rotated_limit hl hs
  have ha : hValue l s = jumpSin s * scaledD l s :=
    (show Tendsto _ _ _ from h).limUnder_eq
  have hb : pValue l s = -(jumpSin s * scaledD l s) :=
    (show Tendsto _ _ _ from h').limUnder_eq
  rw [ha,hb]
  exact ⟨h,h',rfl,rfl⟩

theorem sin_isolated (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, sin ((π:ℂ)*z) ≠ 0 := by
  have hd := ((hasDerivAt_id' s).const_mul (π:ℂ)).csin
  rw [mul_one] at hd
  by_cases h : sin ((π:ℂ)*s) = 0
  · have hn : cos ((π:ℂ)*s) ≠ 0 := by
      intro hc
      have he := Complex.sin_sq_add_cos_sq ((π:ℂ)*s)
      simp [hc,h] at he
    exact hd.eventually_ne (mul_ne_zero hn (ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (hd.continuousAt.tendsto.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem in_strip_near {l : ℝ} {s : ℂ} (hs : stripG l s) :
    ∀ᶠ z in 𝓝[≠] s, stripG l z := by
  have ho : IsOpen {z : ℂ | stripG l z} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
      (isOpen_lt continuous_re (continuous_const (y := l⁻¹)))
  exact (show ∀ᶠ z in 𝓝 s, stripG l z from ho.mem_nhds hs).filter_mono nhdsWithin_le_nhds

theorem scaled_analytic {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    AnalyticAt ℂ (scaledD l) s := by
  have hf : AnalyticAt ℂ (fun v : ℂ => (l:ℂ)^v) s :=
    analyticAt_const.cpow analyticAt_id (ofReal_mem_slitPlane.mpr hl)
  exact hf.mul (ana_d hl (strip_reg hs))

theorem hankel_fractions {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s)
    (hn : sin ((π:ℂ)*s) ≠ 0) :
    scaledD l s = 1/jumpSin s * hValue l s ∧
    scaledD l s = I/(2*sin ((π:ℂ)*s)) * pValue l s := by
  have h := (values_on_strip hl hs).2.2
  rw [h.2,h.1,jumpSin]
  constructor
  · rw [one_div,inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hn)]
  generalize scaledD l s = a
  generalize he : sin ((π:ℂ)*s) = S
  rw [he] at hn
  field_simp
  linear_combination a * I_mul_I

def limitH : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isHankel l s (hValue l s) ∧
    scaledD l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    hValue l s = 2*I*sin ((π:ℂ)*s) * scaledD l s ∧
    (sin ((π:ℂ)*s) ≠ 0 → scaledD l s = 1/jumpSin s * hValue l s) ∧
    AnalyticAt ℂ (scaledD l) s ∧
    Tendsto (fun z => 1/jumpSin z * hValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))

theorem prove_limitH : limitH := by
  intro l hl s hs
  have hv := values_on_strip hl.1 hs
  have ha := scaled_analytic hl.1 hs
  refine ⟨hv.1,(scaled_integral hl.1 hs).2,hv.2.2.1,
    fun h => (hankel_fractions hl.1 hs h).1,ha,?_⟩
  apply (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [in_strip_near hs,sin_isolated s] with z hz hn
  exact (hankel_fractions hl.1 hz hn).1

def limitP : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isRotated l s (pValue l s) ∧ pValue l s = -(jumpSin s * scaledD l s) ∧
    (sin ((π:ℂ)*s) ≠ 0 → scaledD l s = I/(2*sin ((π:ℂ)*s)) * pValue l s) ∧
    AnalyticAt ℂ (scaledD l) s ∧
    Tendsto (fun z => I/(2*sin ((π:ℂ)*z)) * pValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))

theorem prove_limitP : limitP := by
  intro l hl s hs
  have hv := values_on_strip hl.1 hs
  have ha := scaled_analytic hl.1 hs
  refine ⟨hv.2.1,hv.2.2.2.trans (congrArg Neg.neg hv.2.2.1),
    fun h => (hankel_fractions hl.1 hs h).2,ha,?_⟩
  apply (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [in_strip_near hs,sin_isolated s] with z hz hn
  exact (hankel_fractions hl.1 hz hn).2

theorem derivativesAtZero {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s)
    (hz : sin ((π:ℂ)*s) = 0) :
    deriv jumpSin s ≠ 0 ∧
    deriv (hValue l) s = deriv jumpSin s * scaledD l s ∧
    deriv (pValue l) s = -(deriv jumpSin s * scaledD l s) := by
  have hn : cos ((π:ℂ)*s) ≠ 0 := by
    intro hc
    have he := Complex.sin_sq_add_cos_sq ((π:ℂ)*s)
    simp [hc,hz] at he
  have hd := (((hasDerivAt_id' s).const_mul (π:ℂ)).csin).const_mul (2*I)
  rw [mul_one] at hd
  have hd' : HasDerivAt jumpSin (2*I*(cos ((π:ℂ)*s)*(π:ℂ))) s := hd
  have hdne : deriv jumpSin s ≠ 0 := by
    rw [hd'.deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (mul_ne_zero hn (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have ho : IsOpen {z : ℂ | stripG l z} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
      (isOpen_lt continuous_re (continuous_const (y := l⁻¹)))
  have near : ∀ᶠ z in 𝓝 s, stripG l z := ho.mem_nhds hs
  have hj : jumpSin s = 0 := by simp [jumpSin, hz]
  have hp := hd'.differentiableAt.hasDerivAt.mul (scaled_analytic hl hs).differentiableAt.hasDerivAt
  rw [hj,zero_mul,add_zero] at hp
  have hh : HasDerivAt (hValue l) (deriv jumpSin s * scaledD l s) s := by
    apply hp.congr_of_eventuallyEq
    filter_upwards [near] with z h
    exact (values_on_strip hl h).2.2.1
  have hr : HasDerivAt (pValue l) (-(deriv jumpSin s * scaledD l s)) s := by
    apply hh.neg.congr_of_eventuallyEq
    filter_upwards [near] with z h
    exact (values_on_strip hl h).2.2.2
  exact ⟨hdne,hh.deriv,hr.deriv⟩

-- [REPAIR] Equation (3.4) includes zeros of sin(πs) in its strip.
-- Keep the literal quotient at every regular point. At a zero use the
-- ratio of derivatives. Prove the nonvanishing derivative, the equality
-- there, and the punctured limit, so no 0/0 convention is needed.
-- Include existence of both the real integral and the contour limit.
def claim_1 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    IntegrableOn (hankelKernel l s) (Ioi 0) volume ∧
    isHankel l s (hValue l s) ∧
    scaledD l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    scaledD l s = (if sin ((π:ℂ)*s) = 0 then deriv (hValue l) s / deriv jumpSin s
                   else 1 / jumpSin s * hValue l s) ∧
    (sin ((π:ℂ)*s) = 0 → hValue l s = 0 ∧ deriv jumpSin s ≠ 0) ∧
    Tendsto (fun z => 1 / jumpSin z * hValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))

theorem prove_claim_1 : claim_1 := by
  intro l hl s hs
  obtain ⟨hH,heq,hfac,hreg,_,hlim⟩ := prove_limitH l hl s hs
  refine ⟨(scaled_integral hl.1 hs).1,hH,heq,?_,?_,hlim⟩
  · split
    · rename_i hz
      obtain ⟨hne,hd,_⟩ := derivativesAtZero hl.1 hs hz
      rw [hd,mul_div_cancel_left₀ _ hne]
    · exact hreg ‹_›
  intro hz
  exact ⟨by rw [hfac,hz]; ring, (derivativesAtZero hl.1 hs hz).1⟩

-- [REPAIR] Equation (3.5) has the same removable points. Its numerator
-- uses the rotated contour, so its derivative contributes the opposite
-- sign with the same denominator jumpSin. Prove existence, vanishing,
-- the simple zero, and agreement with the punctured limit everywhere.
def claim_2 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isRotated l s (pValue l s) ∧
    scaledD l s = (if sin ((π:ℂ)*s) = 0 then -deriv (pValue l) s / deriv jumpSin s
                   else I / (2*sin ((π:ℂ)*s)) * pValue l s) ∧
    (sin ((π:ℂ)*s) = 0 → pValue l s = 0 ∧ deriv jumpSin s ≠ 0) ∧
    Tendsto (fun z => I / (2*sin ((π:ℂ)*z)) * pValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))

theorem prove_claim_2 : claim_2 := by
  intro l hl s hs
  obtain ⟨hP,hfac,hreg,_,hlim⟩ := prove_limitP l hl s hs
  refine ⟨hP,?_,?_,hlim⟩
  · split
    · rename_i hz
      obtain ⟨hne,_,hd⟩ := derivativesAtZero hl.1 hs hz
      rw [hd, neg_neg, mul_div_cancel_left₀ _ hne]
    · exact hreg ‹_›
  intro hz
  exact ⟨by simp [hfac,jumpSin,hz],(derivativesAtZero hl.1 hs hz).1⟩

end Audit.A9836
