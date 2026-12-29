import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10788

open Filter MeasureTheory Set Complex
open scoped Topology Real

def good (l : ℝ) : Prop := 0 < l ∧ l < 1

noncomputable def param (l : ℝ) : ℂ := (l : ℂ)⁻¹

def stripG (l : ℝ) (s : ℂ) : Prop := 0 < s.re ∧ s.re < l⁻¹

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

noncomputable def negRay (u : ℝ) : ℂ := -(u:ℂ)

noncomputable def circleZ (r θ : ℝ) : ℂ := (r:ℂ) * cexp ((θ:ℂ)*I)

noncomputable def sheet (r θ : ℝ) : ℂ := log (r:ℂ)+(θ:ℂ)*I

noncomputable def pathForm (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  cexp (L u * (s-1)) / (1-z u)^(param l) * deriv z u

noncomputable def contourSum (F : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ) (r R : ℝ) :=
  (∫ u in R..r, F negRay (fun t => sheet t (-π)) u) +
  (∫ θ in -π..π, F (circleZ r) (sheet r) θ) +
  (∫ u in r..R, F negRay (fun t => sheet t π) u)

noncomputable def contourH (l : ℝ) (s : ℂ) := contourSum (pathForm l s)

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

noncomputable def arcUnit (l : ℝ) (s : ℂ) (r θ : ℝ) :=
  I * cexp (I*s*θ) / (1-circleZ r θ)^(param l)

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

theorem arc_int (l : ℝ) (s : ℂ) {r : ℝ} (hr : |r| < 1) :
    IntervalIntegrable (arcIntegrand l s r) volume (-π) π := by
  have hu : Continuous (arcUnit l s r) :=
    unit_cont l s (r := fun _ => r) (t := id) continuous_const continuous_id (fun _ => hr)
  rw [funext (arc_eq l s r)]
  exact (continuous_const.mul hu).intervalIntegrable _ _

theorem ray_form (l : ℝ) (s : ℂ) (θ : ℝ) :
    sheetRay l s θ = fun u => cexp (I*θ*s) * hankelKernel l s u := by
  funext u
  rw [sheetRay,hankelKernel,mul_comm,mul_div_assoc]

theorem pos_interval {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hf.mono_set (fun _ hu => lt_of_le_of_lt ha hu.1))

-- Sheet of the logarithm continued on the indicated path. On the two rays
-- the arguments are -π and π and the circular parameter increases from -π to π.
theorem actualContour (l : ℝ) (s : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    contourH l s r R = threePieces l s r R r := by
  have hu : ∀ u ∈ uIcc r R, 0 < u := by
    intro u h
    exact lt_of_lt_of_le (lt_min hr hR) h.1
  unfold contourH contourSum threePieces smallArc
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply intervalIntegral.integral_congr
    rw [uIcc_comm]
    exact fun u h => ray_pull l s (hu u h) (Or.inl rfl)
  · exact intervalIntegral.integral_congr fun θ _ => arc_pull l s hr θ
  exact intervalIntegral.integral_congr fun u h => ray_pull l s (hu u h) (Or.inr rfl)

-- Radius one is a true failure of local integrability.
theorem chord_small {θ : ℝ} (hθ : θ ∈ Set.Ioc (0:ℝ) 1) :
    0 < ‖1-circleZ 1 θ‖ ∧ ‖1-circleZ 1 θ‖ ≤ θ := by
  rw [circleZ,ofReal_one,one_mul,norm_sub_rev,mul_comm (θ:ℂ)]
  have hp := hθ.1
  have h1 := hθ.2
  refine ⟨?_,Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs,abs_of_pos hp])⟩
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hsin : 0 < Real.sin (θ/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  exact abs_pos.mpr (by positivity)

theorem near_lower {l : ℝ} (hl : good l) (s : ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0:ℝ) 1) :
    θ⁻¹ ≤ Real.exp |s.im| * ‖arcIntegrand l s 1 θ‖ := by
  have hp := hθ.1
  have h1 := hθ.2
  have he : 1 ≤ l⁻¹ := (one_le_inv₀ hl.1).mpr hl.2.le
  obtain ⟨hc,hc'⟩ := chord_small hθ
  have hd : ‖1-circleZ 1 θ‖ ^ l⁻¹ ≤ θ :=
    (Real.rpow_le_rpow_of_exponent_ge hc (hc'.trans h1) he).trans ((Real.rpow_one _).le.trans hc')
  rw [arcIntegrand,norm_div,norm_mul,norm_mul,norm_I,ofReal_one,Complex.one_cpow,norm_one,
    one_mul,one_mul,param,← ofReal_inv,norm_cpow_real,Complex.norm_exp,mul_re,
    ofReal_re,ofReal_im,mul_zero,sub_zero,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
  have hs : 1 ≤ Real.exp |s.im| * Real.exp (-s.im * θ) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    have h := (mul_le_mul_of_nonneg_right (le_abs_self s.im) hp.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) h1)
    linarith
  rw [← mul_div_assoc,← one_div]
  exact div_le_div₀ (by positivity) hs (by positivity) hd

theorem singular_arc {l : ℝ} (hl : good l) (s : ℂ) :
    ¬ IntervalIntegrable (arcIntegrand l s 1) volume (-π) π := by
  intro h
  have hsub : Set.uIcc (0:ℝ) 1 ⊆ Set.uIcc (-π) π := by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    exact Icc_subset_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hfar := (h.mono_set hsub).norm.const_mul (Real.exp |s.im|)
  have hbad : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    refine hfar.mono_fun' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le zero_le_one] at hθ
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hθ.1)]
    exact near_lower hl s hθ
  rw [intervalIntegrable_inv_iff,uIcc_of_le zero_le_one] at hbad
  exact hbad.elim zero_ne_one (fun hh => hh ⟨le_rfl,zero_le_one⟩)

theorem admissible_arc {l : ℝ} (hl : good l) (s : ℂ) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (arcIntegrand l s R) volume (-π) π ↔ R ≠ 1 := by
  constructor
  · rintro hh rfl
    exact singular_arc hl s hh
  intro hn
  let d := |1-R|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have hm : Measurable (arcIntegrand l s R) := by
    unfold arcIntegrand circleZ
    fun_prop
  refine (intervalIntegrable_const (c := R^s.re * Real.exp (|s.im| * π) / d^l⁻¹)).mono_fun'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ
  have ht : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le,hθ.2⟩
  have hg : ‖cexp (I*s*θ)‖ ≤ Real.exp (|s.im| * π) := by
    rw [Complex.norm_exp,Real.exp_le_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
      mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact (le_abs_self _).trans (by rw [abs_mul,abs_neg];exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have he : d ≤ ‖1-circleZ R θ‖ := by
    have h := abs_norm_sub_norm_le (1:ℂ) (circleZ R θ)
    rwa [norm_one,norm_circleZ,abs_of_pos hR] at h
  have hp := hl.1
  rw [arcIntegrand,norm_div,norm_mul,norm_mul,norm_I,one_mul,norm_cpow_eq_rpow_re_of_pos hR,
    param,← ofReal_inv,norm_cpow_real]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)
    (Real.rpow_le_rpow hd.le he (by positivity))

-- Cauchy–Goursat on a rectangle in logarithmic coordinates. This proves
-- radius independence without differentiating a singular improper integral.
noncomputable def logIntegrand (l : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  cexp (z*s)/(1-cexp z)^param l

theorem log_regular (l : ℝ) (s : ℂ) {z : ℂ} (hz : z.re < 0) :
    DifferentiableAt ℂ (logIntegrand l s) z := by
  have hm : 1-cexp z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [sub_re,one_re,sub_pos]
    exact (re_le_norm _).trans_lt (by rwa [Complex.norm_exp,Real.exp_lt_one_iff])
  have hd : DifferentiableAt ℂ (fun w => 1-cexp w) z := by fun_prop
  exact (show DifferentiableAt ℂ (fun w => cexp (w*s)) z by fun_prop).div
    (hd.cpow_const hm) (Complex.cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero hm)))

theorem vertical_arc (l : ℝ) (s : ℂ) (u : ℝ) :
    I • (∫ θ : ℝ in -π..π, logIntegrand l s ((u:ℂ)+θ*I)) = smallArc l s (Real.exp u) := by
  rw [← intervalIntegral.integral_smul,smallArc]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [smul_eq_mul,logIntegrand,arcIntegrand,circleZ,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp,ofReal_exp,Complex.exp_add,add_mul,Complex.exp_add,
    show (θ:ℂ)*I*s = I*s*θ by ring]
  ring

theorem horizontal_ray (l : ℝ) (s : ℂ) (a b θ : ℝ) (hθ : θ = -π ∨ θ = π) :
    (∫ x : ℝ in a..b, logIntegrand l s ((x:ℂ)+θ*I)) =
    ∫ u in Real.exp a..Real.exp b, sheetRay l s θ u := by
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := Real.exp) (f' := Real.exp) Real.continuous_exp.continuousOn
    (fun x _ => Real.hasDerivAt_exp x) (fun x _ => (Real.exp_pos x).le)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [Function.comp_apply]
  rw [logIntegrand,Complex.real_smul,sheetRay,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp,ofReal_exp,Complex.exp_add,sheet_ends hθ,mul_neg_one,sub_neg_eq_add,
    add_mul,Complex.exp_add,show (θ:ℂ)*I*s = I*θ*s by ring,
    mul_sub,mul_one,Complex.exp_sub]
  field_simp

theorem small_rectangle (l : ℝ) (s : ℂ) {r R : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hR : 0 < R) (hR1 : R < 1) :
    contourH l s r R = smallArc l s R := by
  obtain ⟨a,rfl⟩ : ∃ a, Real.exp a = r := ⟨Real.log r,Real.exp_log hr⟩
  obtain ⟨b,rfl⟩ : ∃ b, Real.exp b = R := ⟨Real.log R,Real.exp_log hR⟩
  have hb := Real.exp_lt_one_iff.mp hR1
  have ha := Real.exp_lt_one_iff.mp hr1
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (logIntegrand l s) ⟨a,-π⟩ ⟨b,π⟩ (by
      intro z hz
      have hh : z.re ≤ max a b := hz.1.2
      exact (log_regular l s (hh.trans_lt (max_lt ha hb))).differentiableWithinAt)
  change (∫ x : ℝ in a..b, logIntegrand l s ((x:ℂ)+((-π:ℝ):ℂ)*I)) -
    (∫ x : ℝ in a..b, logIntegrand l s ((x:ℂ)+(π:ℂ)*I)) +
    I • (∫ θ : ℝ in -π..π, logIntegrand l s ((b:ℂ)+θ*I)) -
    I • (∫ θ : ℝ in -π..π, logIntegrand l s ((a:ℂ)+θ*I)) = 0 at hc
  rw [horizontal_ray l s a b _ (.inl rfl),horizontal_ray l s a b _ (.inr rfl),
    vertical_arc,vertical_arc] at hc
  rw [actualContour l s hr hR,threePieces,intervalIntegral.integral_symm]
  linear_combination (norm := ring) -hc

noncomputable def arcMoment (l : ℝ) (s : ℂ) (r : ℝ) :=
  ∫ θ in -π..π, arcUnit l s r θ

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
  rw [Complex.zero_cpow (show s ≠ 0 by rintro rfl; simp at hs),zero_mul] at hu
  exact hu.congr' (Eventually.of_forall (fun r => (arc_split l s r).symm))

noncomputable def jumpSin (s : ℂ) := 2*I*sin ((π:ℂ)*s)

theorem jump_formula (s : ℂ) :
    cexp (I*(π:ℂ)*s)-cexp (I*((-π:ℝ):ℂ)*s) = jumpSin s := by
  rw [jumpSin,Complex.sin,ofReal_neg,
    show I*(π:ℂ)*s = (π:ℂ)*s*I by ring,show I* -(π:ℂ)*s = -((π:ℂ)*s)*I by ring]
  generalize cexp (-((π:ℂ)*s)*I) = a
  generalize cexp ((π:ℂ)*s*I) = b
  linear_combination (b-a)*I_mul_I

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

theorem pieces_formula (l : ℝ) (s : ℂ) (r R ρ : ℝ) :
    threePieces l s r R ρ = jumpSin s * (∫ u in r..R, hankelKernel l s u) + smallArc l s ρ := by
  rw [threePieces, ray_form, ray_form, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_symm R r, ← jump_formula]
  ring

theorem arc_from_zero {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    smallArc l s r = jumpSin s * (∫ u in (0:ℝ)..r, hankelKernel l s u) := by
  have hi := (scaled_integral hl hs).1
  have hsm := ray_small hi
  have ht := (tendsto_const_nhds (x := jumpSin s) |>.mul
    ((tendsto_const_nhds (x := ∫ u in (0:ℝ)..r, hankelKernel l s u)).sub hsm)).add
      (small_arc_zero l hs.1)
  rw [sub_zero,add_zero] at ht
  apply tendsto_nhds_unique (l := 𝓝[>] (0:ℝ)) (f := fun _ : ℝ => smallArc l s r) tendsto_const_nhds
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have e := small_rectangle l s ht.1 (ht.2.trans hr1) hr hr1
  rw [actualContour _ _ ht.1 hr,pieces_formula] at e
  rw [← e, ← intervalIntegral.integral_add_adjacent_intervals
    (pos_interval hi le_rfl ht.1.le) (pos_interval hi ht.1.le ht.2.le)]
  ring

theorem actual_finite {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s)
    {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 0 < R) :
    contourH l s r R = jumpSin s * (∫ u in (0:ℝ)..R, hankelKernel l s u) := by
  have hi := (scaled_integral hl hs).1
  have h : IntervalIntegrable (hankelKernel l s) volume r R := by
    rcases le_total r R with h|h
    · exact pos_interval hi hr.le h
    exact (pos_interval hi hR.le h).symm
  rw [actualContour _ _ hr hR,pieces_formula,arc_from_zero hl hs hr hr1,
    ← intervalIntegral.integral_add_adjacent_intervals (pos_interval hi le_rfl hr.le) h]
  ring

-- Extend the two half-arcs separately across the cut at positive real z>1.
noncomputable def cap (l : ℝ) (s w z : ℂ) : ℂ :=
  cexp (z*s+(log w-log (w*(1-cexp z)))*param l)

theorem cap_regular (l : ℝ) (s w z : ℂ) (h : w*(1-cexp z) ∈ slitPlane) :
    DifferentiableAt ℂ (cap l s w) z := by
  have hd : DifferentiableAt ℂ (fun t => w*(1-cexp t)) z := by fun_prop
  exact ((show DifferentiableAt ℂ (fun t => t*s) z by fun_prop).add
    ((differentiableAt_const _).sub (hd.clog h) |>.mul_const (param l))).cexp

theorem outside_ne {z : ℂ} (hz : 0 < z.re) : 1-cexp z ≠ 0 := by
  have ht : 1 < ‖cexp z‖ := by rwa [Complex.norm_exp,Real.one_lt_exp_iff]
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at ht
  exact lt_irrefl _ ht

theorem cap_slit {w z : ℂ} (hw : w ≠ 0) (hz : 0 < z.re)
    (h : 0 ≤ (w*(1-cexp z)).re) : w*(1-cexp z) ∈ slitPlane := by
  rcases h.eq_or_lt with h|h
  · right
    intro hi
    exact mul_ne_zero hw (outside_ne hz) (Complex.ext h.symm hi)
  exact Or.inl h

theorem cap_top {z : ℂ} (hz : 0 < z.re) (ha : 0 ≤ z.im) (hb : z.im ≤ π) :
    I*(1-cexp z) ∈ slitPlane := by
  apply cap_slit I_ne_zero hz
  simp only [mul_re,I_re,I_im,zero_mul,one_mul,sub_im,one_im,Complex.exp_im,zero_sub,neg_neg]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ha hb)

theorem cap_bottom {z : ℂ} (hz : 0 < z.re) (ha : -π ≤ z.im) (hb : z.im ≤ 0) :
    -I*(1-cexp z) ∈ slitPlane := by
  apply cap_slit (neg_ne_zero.mpr I_ne_zero) hz
  simp only [neg_mul,neg_re,mul_re,I_re,I_im,zero_mul,one_mul,sub_im,one_im,
    Complex.exp_im,zero_sub,neg_neg,neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le hb ha)

theorem cap_equal (l : ℝ) (s : ℂ) {w z : ℂ} (hw : w ≠ 0) (hz : 0 < z.re)
    (h : arg w + arg (1-cexp z) ∈ Ioc (-π) π) :
    cap l s w z = logIntegrand l s z := by
  rw [cap,logIntegrand,cpow_def_of_ne_zero (outside_ne hz),
    Complex.log_mul hw (outside_ne hz) h,← Complex.exp_sub]
  congr 1
  ring

theorem cap_upper (l : ℝ) (s : ℂ) {z : ℂ} (hz : 0 < z.re)
    (ha : 0 < z.im) (hb : z.im < π) : cap l s I z = logIntegrand l s z := by
  have hn : arg (1-cexp z) < 0 := by
    rw [arg_neg_iff,sub_im,one_im,sub_neg,Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ha hb)
  apply cap_equal _ _ I_ne_zero hz
  rw [arg_I]
  exact ⟨by linarith [Real.pi_pos,neg_pi_lt_arg (1-cexp z)],by linarith [Real.pi_pos]⟩

theorem cap_lower (l : ℝ) (s : ℂ) {z : ℂ} (hz : 0 < z.re)
    (ha : -π ≤ z.im) (hb : z.im ≤ 0) : cap l s (-I) z = logIntegrand l s z := by
  have hn : 0 ≤ arg (1-cexp z) := by
    rw [arg_nonneg_iff,sub_im,one_im,sub_nonneg,Complex.exp_im]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hb ha)
  apply cap_equal _ _ (neg_ne_zero.mpr I_ne_zero) hz
  rw [arg_neg_I]
  exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos,arg_le_pi (1-cexp z)]⟩

theorem cap_pi (l : ℝ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    cap l s I ((a:ℂ)+π*I) = logIntegrand l s ((a:ℂ)+π*I) := by
  apply cap_equal _ _ I_ne_zero (by simpa using ha)
  rw [arg_I,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one,sub_neg_eq_add,
    ← ofReal_exp,← ofReal_one,← ofReal_add,arg_ofReal_of_nonneg (by positivity)]
  exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

noncomputable def cutKernel (l : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) / ((u:ℂ)-1)^(param l)

noncomputable def side (l : ℝ) (s w : ℂ) (x a b : ℝ) : ℂ :=
  I • (∫ θ : ℝ in a..b, cap l s w ((x:ℂ)+θ*I))

theorem vertical_point (l : ℝ) (s : ℂ) (u θ : ℝ) :
    I • logIntegrand l s ((u:ℂ)+θ*I) = arcIntegrand l s (Real.exp u) θ := by
  rw [smul_eq_mul,logIntegrand,arcIntegrand,circleZ,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp,ofReal_exp,Complex.exp_add,add_mul,Complex.exp_add,
    show (θ:ℂ)*I*s = I*s*θ by ring]
  ring

theorem outer_split {l : ℝ} (hl : good l) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    side l s (-I) a (-π) 0 + side l s I a 0 π = smallArc l s (Real.exp a) := by
  have h := (admissible_arc hl s (Real.exp_pos a)).mpr (Real.one_lt_exp_iff.mpr ha).ne'
  have low := neg_nonpos.mpr Real.pi_pos.le
  have high := Real.pi_pos.le
  have hlo : IntervalIntegrable (arcIntegrand l s (Real.exp a)) volume (-π) 0 := by
    apply h.mono_set
    rw [uIcc_of_le low,uIcc_of_le (low.trans high)]
    exact Icc_subset_Icc le_rfl high
  have hhi : IntervalIntegrable (arcIntegrand l s (Real.exp a)) volume 0 π := by
    apply h.mono_set
    rw [uIcc_of_le high,uIcc_of_le (low.trans high)]
    exact Icc_subset_Icc low le_rfl
  rw [smallArc,← intervalIntegral.integral_add_adjacent_intervals hlo hhi,
    side,side,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le low
    intro θ hθ
    dsimp only
    rw [cap_lower _ _ (by simpa using ha) (by simpa using hθ.1.le)
      (by simpa using hθ.2.le),vertical_point]
  apply intervalIntegral.integral_congr_Ioo_of_le high
  intro θ hθ
  dsimp only
  rw [cap_upper _ _ (by simpa using ha) (by simpa using hθ.1) (by simpa using hθ.2),
    vertical_point]

theorem cap_axis (l : ℝ) (s : ℂ) {w : ℂ} {θ : ℝ} (hw : w ≠ 0)
    (hw' : log w - log (-w) = I*(θ:ℂ)) {x : ℝ} (hx : 0 < x) :
    cap l s w (x:ℂ) =
      cexp (I*θ*param l) * Real.exp x * cutKernel l s (Real.exp x) := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  rw [cap,cutKernel,cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    show (Real.exp x:ℂ)-1 = ((Real.exp x-1:ℝ):ℂ) by simp]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp,← ofReal_exp,
    show w*(1-(Real.exp x:ℂ)) = (-w)*((Real.exp x-1:ℝ):ℂ) by push_cast;ring,
    Complex.log_mul_ofReal _ hp _ (neg_ne_zero.mpr hw),
    show log w - ((Real.log (Real.exp x-1):ℂ) + log (-w)) =
      I*(θ:ℂ) - Real.log (Real.exp x-1) by rw [← hw'];ring,
    ← Complex.ofReal_log hp.le,ofReal_exp,← Complex.exp_add,← mul_div_assoc,
    ← Complex.exp_add,← Complex.exp_sub]
  congr 1
  ring

theorem horizontal_cut (l : ℝ) (s : ℂ) {w : ℂ} {θ : ℝ} (hw : w ≠ 0)
    (hw' : log w - log (-w) = I*(θ:ℂ)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in a..b, cap l s w (x:ℂ)) =
    cexp (I*θ*param l) * ∫ u in Real.exp a..Real.exp b, cutKernel l s u := by
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := Real.exp) (f' := Real.exp) Real.continuous_exp.continuousOn
    (fun x _ => Real.hasDerivAt_exp x) (fun x _ => (Real.exp_pos x).le),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only [Function.comp_apply]
  rw [cap_axis l s hw hw' (lt_of_lt_of_le (lt_min ha hb) hx.1), Complex.real_smul,mul_assoc]

theorem outer_rectangle {l : ℝ} (hl : good l) (s : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    smallArc l s (Real.exp b) - smallArc l s (Real.exp a) =
    jumpSin s * (∫ u in Real.exp a..Real.exp b, hankelKernel l s u) -
    jumpSin (param l) * (∫ u in Real.exp a..Real.exp b, cutKernel l s u) := by
  have hab : ∀ x ∈ uIcc a b, 0 < x := fun _ h => (lt_min ha hb).trans_le h.1
  have top := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (cap l s I) ⟨a,0⟩ ⟨b,π⟩ (by
      intro z hz
      have hm : z.im ∈ uIcc 0 π := hz.2
      rw [uIcc_of_le Real.pi_pos.le] at hm
      exact (cap_regular _ _ _ _ (cap_top (hab _ hz.1) hm.1 hm.2)).differentiableWithinAt)
  have bot := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (cap l s (-I)) ⟨a,-π⟩ ⟨b,0⟩ (by
      intro z hz
      have hm : z.im ∈ uIcc (-π) 0 := hz.2
      rw [uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at hm
      exact (cap_regular _ _ _ _ (cap_bottom (hab _ hz.1) hm.1 hm.2)).differentiableWithinAt)
  have t : (∫ x : ℝ in a..b, cap l s I ((x:ℂ)+(π:ℂ)*I)) =
      (∫ u in Real.exp a..Real.exp b, sheetRay l s π u) := by
    rw [← horizontal_ray l s a b _ (.inr rfl)]
    exact intervalIntegral.integral_congr (fun x hx => cap_pi l s (hab x hx))
  have u : (∫ x : ℝ in a..b, cap l s (-I) ((x:ℂ)+((-π:ℝ):ℂ)*I)) =
      (∫ u in Real.exp a..Real.exp b, sheetRay l s (-π) u) := by
    rw [← horizontal_ray l s a b _ (.inl rfl)]
    apply intervalIntegral.integral_congr
    intro x hx
    apply cap_lower _ _ (by simpa using hab x hx) (by simp)
      (by simpa using (neg_nonpos.mpr Real.pi_pos.le))
  change (∫ x : ℝ in a..b, cap l s I ((x:ℂ)+((0:ℝ):ℂ)*I)) -
    (∫ x : ℝ in a..b, cap l s I ((x:ℂ)+(π:ℂ)*I)) +
    side l s I b 0 π - side l s I a 0 π = 0 at top
  change (∫ x : ℝ in a..b, cap l s (-I) ((x:ℂ)+((-π:ℝ):ℂ)*I)) -
    (∫ x : ℝ in a..b, cap l s (-I) ((x:ℂ)+((0:ℝ):ℂ)*I)) +
    side l s (-I) b (-π) 0 - side l s (-I) a (-π) 0 = 0 at bot
  have hp : log I - log (-I) = I*(π:ℂ) := by rw [log_I,log_neg_I];ring
  have hn : log (-I) - log (- -I) = I*((-π:ℝ):ℂ) := by rw [neg_neg,ofReal_neg,mul_neg,← hp];ring
  simp only [ofReal_zero,zero_mul,add_zero] at top bot
  rw [t,ray_form,intervalIntegral.integral_const_mul,
    horizontal_cut _ _ I_ne_zero hp ha hb] at top
  rw [u,ray_form,intervalIntegral.integral_const_mul,
    horizontal_cut _ _ (neg_ne_zero.mpr I_ne_zero) hn ha hb] at bot
  rw [← outer_split hl s hb, ← outer_split hl s ha, ← jump_formula, ← jump_formula]
  linear_combination (norm := ring) top+bot

noncomputable def farBound (l : ℝ) (s : ℂ) (R : ℝ) :=
  (2:ℝ)^l⁻¹ * Real.exp (|s.im| * π) * R^(-(l⁻¹-s.re))

theorem far_bound {l : ℝ} (hl : 0 < l) (s : ℂ) {R : ℝ} (hR : 2 ≤ R)
    (θ : ℝ) (hθ : θ ∈ uIoc (-π) π) :
    ‖arcIntegrand l s R θ‖ ≤ farBound l s R := by
  have hp : 0 < R := by linarith
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ
  have ht : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le,hθ.2⟩
  have hn : ‖cexp (I*s*θ)‖ ≤ Real.exp (|s.im| * π) := by
    rw [Complex.norm_exp,Real.exp_le_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
      mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact (le_abs_self _).trans (by rw [abs_mul,abs_neg];exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have hd : R/2 ≤ ‖1-circleZ R θ‖ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_circleZ,abs_of_pos hp,norm_one]
    linarith
  rw [arcIntegrand,norm_div,norm_mul,norm_mul,norm_I,one_mul,norm_cpow_eq_rpow_re_of_pos hp,
    param, ← ofReal_inv, norm_cpow_real]
  calc
    _ ≤ (R^s.re*Real.exp (|s.im| * π)) / (R/2)^l⁻¹ := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
        (Real.rpow_le_rpow (by positivity) hd (by positivity))
    _ = _ := by
      rw [farBound,neg_sub,Real.rpow_sub hp,Real.div_rpow hp.le (by norm_num)]
      simp only [div_eq_mul_inv,mul_inv,inv_inv]
      ring

theorem large_arc_zero {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < l⁻¹) :
    Tendsto (smallArc l s) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul
    ((2:ℝ)^l⁻¹ * Real.exp (|s.im| * π))).mul_const |π - -π|
  rw [mul_zero,zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with R
    exact norm_nonneg _
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact intervalIntegral.norm_integral_le_of_norm_le_const (far_bound hl s hR)

noncomputable def rotatedForm (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  cexp (L u * (s-1)) / (1+(-z u))^(param l) * deriv (fun t => -z t) u

noncomputable def contourP (l : ℝ) (s : ℂ) := contourSum (rotatedForm l s)

theorem contour_rotation (l : ℝ) (s : ℂ) (r R : ℝ) :
    contourP l s r R = -contourH l s r R := by
  unfold contourP contourH contourSum rotatedForm pathForm
  simp only [deriv.fun_neg,mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg]
  ring

def hCuts : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ atTop

theorem h_cuts_small : Tendsto Prod.fst hCuts (𝓝[>] (0:ℝ)) := tendsto_fst

theorem h_cuts_large : Tendsto Prod.snd hCuts atTop := tendsto_snd

theorem valid_cuts : ∀ᶠ p in hCuts, 0 < p.1 ∧ p.1 < 1 ∧ p.1 < p.2 := by
  filter_upwards [h_cuts_small.eventually (Ioo_mem_nhdsGT zero_lt_one),
    h_cuts_large.eventually (eventually_gt_atTop 1)] with p hr hR
  exact ⟨hr.1,hr.2,lt_trans hr.2 hR⟩

theorem cut_integrable {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : stripG l s) {R : ℝ} (hR : 1 < R) :
    IntegrableOn (cutKernel l s) (Ioi R) volume := by
  have hf := (scaled_integral hl hs).1.mono_set (Ioi_subset_Ioi (zero_lt_one.trans hR).le)
  have hm : Measurable (cutKernel l s) := by unfold cutKernel;fun_prop
  refine (hf.integrable.norm.const_mul (((1+R)/(R-1))^l⁻¹)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h := mem_Ioi.mp hu
  have hd : 0 < R-1 := sub_pos.mpr hR
  have hu1 : 0 < u-1 := sub_pos.mpr (hR.trans h)
  have hp : 0 < u := zero_lt_one.trans (hR.trans h)
  have hq : 0 < 1+u := by positivity
  have he : (1+u)/(u-1) ≤ (1+R)/(R-1) := by
    rw [div_le_div_iff₀ hu1 hd]
    linarith
  have hb := Real.rpow_le_rpow (by positivity : 0 ≤ (1+u)/(u-1)) he (inv_pos.mpr hl).le
  rw [cutKernel,hankelKernel,norm_div,norm_div,param,← ofReal_inv,norm_cpow_real,norm_cpow_real,
    show (u:ℂ)-1=((u-1:ℝ):ℂ) by simp,show 1+(u:ℂ)=((1+u:ℝ):ℂ) by simp,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hu1,abs_of_pos hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [Real.div_rpow hq.le hu1.le]
  have hn := (Real.rpow_pos_of_pos hq l⁻¹).ne'
  have hd' := (Real.rpow_pos_of_pos hu1 l⁻¹).ne'
  exact le_of_eq (by field_simp)

theorem outer_exact {l : ℝ} (hl : good l) {s : ℂ} (hs : stripG l s) {R : ℝ} (hR : 1 < R) :
    smallArc l s R =
      jumpSin (param l) * (∫ u in Ioi R, cutKernel l s u) -
      jumpSin s * (∫ u in Ioi R, hankelKernel l s u) := by
  have hf := (scaled_integral hl.1 hs).1.mono_set (Ioi_subset_Ioi (zero_lt_one.trans hR).le)
  have hg := cut_integrable hl.1 hs hR
  have ht := ((intervalIntegral_tendsto_integral_Ioi R hg tendsto_id).const_mul
    (jumpSin (param l))).sub ((intervalIntegral_tendsto_integral_Ioi R hf tendsto_id).const_mul
      (jumpSin s))
  have hu := (tendsto_const_nhds (x := smallArc l s R)).sub (large_arc_zero hl.1 hs.2)
  rw [sub_zero] at hu
  apply tendsto_nhds_unique hu
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hx := outer_rectangle hl s (Real.log_pos hR) (Real.log_pos hT)
  rw [Real.exp_log (zero_lt_one.trans hR),Real.exp_log (zero_lt_one.trans hT)] at hx
  dsimp only [id_eq]
  linear_combination (norm := ring) hx

theorem jump_zeros (s : ℂ) : jumpSin s = 0 ↔ ∃ n : ℤ, s = n := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  simp only [jumpSin, mul_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero, false_or, Complex.sin_eq_zero_iff]
  exact exists_congr fun n => by rw [mul_comm (π:ℂ),mul_left_inj' hp]

theorem hankel_positive (l t : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < (hankelKernel l t u).re := by
  have hm : 0 < 1+u := by positivity
  rw [hankelKernel,param,← ofReal_inv,show (t:ℂ)-1=((t-1:ℝ):ℂ) by simp,
    show 1+(u:ℂ)=((1+u:ℝ):ℂ) by simp,← ofReal_cpow hm.le,← ofReal_cpow hu.le,
    ← ofReal_div,ofReal_re]
  exact div_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hm _)

theorem cut_positive (l t : ℝ) {u : ℝ} (hu : 1 < u) :
    0 < (cutKernel l t u).re := by
  have hm : 0 < u-1 := sub_pos.mpr hu
  have hp := zero_lt_one.trans hu
  rw [cutKernel,param,← ofReal_inv,show (t:ℂ)-1=((t-1:ℝ):ℂ) by simp,
    show (u:ℂ)-1=((u-1:ℝ):ℂ) by simp,← ofReal_cpow hm.le,← ofReal_cpow hp.le,
    ← ofReal_div,ofReal_re]
  exact div_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hm _)

theorem re_integral_pos {f : ℝ → ℂ} {S : Set ℝ} (hm : MeasurableSet S)
    (hv : 0 < volume S) (hi : IntegrableOn f S volume) (hp : ∀ x ∈ S, 0 < (f x).re) :
    0 < (∫ x in S, f x).re := by
  change 0 < RCLike.re (∫ x in S, f x)
  rw [← integral_re hi.integrable]
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem hm] with x hx using (hp x hx).le)
    hi.integrable.re).mpr (hv.trans_le (measure_mono fun x hx =>
      ⟨Function.mem_support.mpr (hp x hx).ne',hx⟩))

theorem ray_positive {l t : ℝ} (hl : 0 < l) (hs : stripG l t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    0 < (∫ u in a..b, hankelKernel l t u).re := by
  rw [intervalIntegral.integral_of_le hb.le]
  exact re_integral_pos measurableSet_Ioc (((Measure.measure_Ioo_pos _).mpr hb).trans_le (measure_mono Ioo_subset_Ioc_self))
    ((scaled_integral hl hs).1.mono_set fun _ hx => ha.trans_lt hx.1)
    (fun _ hx => hankel_positive _ _ (ha.trans_lt hx.1))

theorem outside_positive {l t : ℝ} (hl : 0 < l) (hs : stripG l t)
    {R : ℝ} (hR : 1 < R) :
    0 < (∫ u in Ioi R, hankelKernel l t u).re ∧
    0 < (∫ u in Ioi R, cutKernel l t u).re := by
  have hm : 0 < volume (Ioi R) := by simp
  have h := zero_lt_one.trans hR
  exact ⟨re_integral_pos measurableSet_Ioi hm
    ((scaled_integral hl hs).1.mono_set (Ioi_subset_Ioi h.le))
    (fun _ hx => hankel_positive _ _ (h.trans hx)),
    re_integral_pos measurableSet_Ioi hm (cut_integrable hl hs hR)
      (fun _ hx => cut_positive _ _ (hR.trans hx))⟩

noncomputable def printed (l : ℝ) (s : ℂ) (r R : ℝ) :=
  threePieces l s r R R

theorem middle_difference (l : ℝ) (s : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    contourH l s r R - printed l s r R = smallArc l s r - smallArc l s R := by
  rw [actualContour l s hr hR,printed,pieces_formula,pieces_formula]
  ring

theorem inner_error (l : ℝ) (s : ℂ)
    {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 0 < R) (hR1 : R < 1) :
    printed l s r R - contourH l s r R =
      jumpSin s * ∫ u in r..R, hankelKernel l s u := by
  rw [small_rectangle _ _ hr hr1 hR hR1,printed,pieces_formula]
  ring

theorem outer_error {l : ℝ} (hl : good l) {s : ℂ} (hs : stripG l s)
    {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) :
    contourH l s r R - printed l s r R =
      jumpSin s * ((∫ u in (0:ℝ)..r, hankelKernel l s u) +
        (∫ u in Ioi R, hankelKernel l s u)) -
      jumpSin (param l) * (∫ u in Ioi R, cutKernel l s u) := by
  rw [middle_difference _ _ hr (zero_lt_one.trans hR),arc_from_zero hl.1 hs hr hr1,
    outer_exact hl hs hR]
  ring

theorem real_inner_equal {l : ℝ} (hl : good l) {t : ℝ} (hs : stripG l t)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1) :
    contourH l t r R = printed l t r R ↔ ∃ n : ℤ, (t:ℂ) = n := by
  have hn : (∫ u in r..R, hankelKernel l t u) ≠ 0 := by
    intro h
    simpa [h] using (ray_positive hl.1 hs hr.le hrR)
  rw [eq_comm,← sub_eq_zero,inner_error l t hr (hrR.trans hR) (hr.trans hrR) hR,
    mul_eq_zero,or_iff_left hn,jump_zeros]

theorem real_outer_equal {l : ℝ} (hl : good l) {t : ℝ} (hs : stripG l t)
    {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) :
    ((∃ n : ℤ, param l = n) → (contourH l t r R = printed l t r R ↔ ∃ n : ℤ, (t:ℂ) = n)) ∧
    ((∃ n : ℤ, (t:ℂ) = n) → (contourH l t r R = printed l t r R ↔ ∃ n : ℤ, param l = n)) := by
  obtain ⟨ha,hb⟩ := outside_positive hl.1 hs hR
  have hn : (∫ u in (0:ℝ)..r, hankelKernel l t u) + (∫ u in Ioi R, hankelKernel l t u) ≠ 0 := by
    have hx := add_pos (ray_positive hl.1 hs le_rfl hr) ha
    rw [← add_re] at hx
    intro h
    simp [h] at hx
  have hm : (∫ u in Ioi R, cutKernel l t u) ≠ 0 := by
    intro h
    simp [h] at hb
  rw [← sub_eq_zero,outer_error hl hs hr hr1 hR,← jump_zeros,← jump_zeros]
  constructor
  · intro h
    rw [h,zero_mul,sub_zero,mul_eq_zero,or_iff_left hn]
  intro h
  rw [h,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,or_iff_left hm]

theorem defect_limit {l : ℝ} (hl : good l) {s : ℂ} (hs : stripG l s) :
    Tendsto (fun p : ℝ × ℝ => contourH l s p.1 p.2 - printed l s p.1 p.2)
      hCuts (𝓝 0) := by
  have ht := ((small_arc_zero l hs.1).comp h_cuts_small).sub
    ((large_arc_zero hl.1 hs.2).comp h_cuts_large)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [valid_cuts] with p hp
  exact (middle_difference l s hp.1 (hp.1.trans hp.2.2)).symm

-- [REPAIR] L405-414, (3.2)-(3.3). The first equality uses the path in
-- L409: its circle has radius r = delta and is traversed counterclockwise.
-- The next equality is derived, not stipulated in contourH. The logarithms
-- on the incoming and outgoing rays have imaginary parts -pi and +pi.
-- The printed L412 uses R instead, exactly as retained in 'printed'.
-- We do not assert this equality unconditionally: the following two
-- differences quantify the correction by integrals on the positive ray,
-- including the jump across the cut at 1 when R>1. If R=1, the printed
-- integrand is not locally integrable, so no value for it is used.
-- [ADDITION] The integrability statements specify when the actual
-- integrals exist. The jump formulas, independence of the inner radius,
-- real-parameter equality tests, and the joint error limit are deductions.
-- They are not additional hypotheses and are not attributed to the authors.
-- L415 takes both limits. The limit does not imply finite equality.
-- Rotation (L422-425) is a separate lemma, not part of the asserted (3.3).
def claim_1 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    (∀ r R : ℝ, 0 < r → r < 1 → r < R →
      contourH l s r R = threePieces l s r R r ∧
      contourH l s r R = jumpSin s * (∫ u in (0:ℝ)..R, hankelKernel l s u) ∧
      IntervalIntegrable (sheetRay l s (-π)) volume R r ∧
      IntervalIntegrable (arcIntegrand l s r) volume (-π) π ∧
      IntervalIntegrable (sheetRay l s π) volume r R ∧
      (IntervalIntegrable (arcIntegrand l s R) volume (-π) π ↔ R ≠ 1) ∧
      (R < 1 →
        printed l s r R - contourH l s r R = jumpSin s * (∫ u in r..R, hankelKernel l s u)) ∧
      (1 < R → IntegrableOn (cutKernel l s) (Ioi R) volume ∧
        contourH l s r R - printed l s r R =
          jumpSin s * ((∫ u in (0:ℝ)..r, hankelKernel l s u) +
            (∫ u in Ioi R, hankelKernel l s u)) -
          jumpSin (param l) * (∫ u in Ioi R, cutKernel l s u))) ∧
    Tendsto (fun p : ℝ × ℝ => contourH l s p.1 p.2 - printed l s p.1 p.2)
      hCuts (𝓝 0)

theorem prove_claim_1 : claim_1 := by
  intro l hl s hs
  refine ⟨?_,defect_limit hl hs⟩
  intro r R hr hr1 hrR
  have hR := hr.trans hrR
  have hi := pos_interval (scaled_integral hl.1 hs).1 hr.le hrR.le
  refine ⟨actualContour l s hr hR, actual_finite hl.1 hs hr hr1 hR, ?_,
    arc_int l s (by rwa [abs_of_pos hr]), ?_,admissible_arc hl s hR,
    inner_error l s hr hr1 hR,fun h =>
      ⟨cut_integrable hl.1 hs h, outer_error hl hs hr hr1 h⟩⟩
  · rw [ray_form]
    exact hi.symm.const_mul _
  rw [ray_form]
  exact hi.const_mul _

end Audit.A10788
