import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9829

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

-- [REPAIR] Section 3, (3.2) and (3.3). r denotes δ. Both occurrences
-- of the radius in the printed middle integrand say R, but the specified
-- contour traverses the circle of radius δ. Use δ for that integral.
-- For comparison keep the expression with the printed radius R explicitly
-- and compute the difference whenever its middle integral exists.
-- [REPAIR] Prove the three separate interval-integrability conclusions for
-- both directed ray integrals and the actual arc. None is an input hypothesis.
-- The inner radius is positive and less than 1. The ray endpoint is -R
-- with R positive. No exclusion R ≠ 1 or ordering of the radii is required.
def claim_1 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s → ∀ r R : ℝ, 0 < r → r < 1 → 0 < R →
    IntervalIntegrable (sheetRay l s (-π)) volume R r ∧
    IntervalIntegrable (arcIntegrand l s r) volume (-π) π ∧
    IntervalIntegrable (sheetRay l s π) volume r R ∧
    contourH l s r R = threePieces l s r R r ∧
    (IntervalIntegrable (arcIntegrand l s R) volume (-π) π →
      contourH l s r R - threePieces l s r R R = smallArc l s r - smallArc l s R)

theorem prove_claim_1 : claim_1 := by
  intro l hl s hs r R hr h1 hR
  have hi : IntervalIntegrable (hankelKernel l s) volume r R := by
    rcases le_total r R with h | h
    · exact pos_interval (scaled_integral hl.1 hs).1 hr.le h
    · exact (pos_interval (scaled_integral hl.1 hs).1 hR.le h).symm
  have eq := actualContour l s hr hR
  rw [ray_form, ray_form]
  refine ⟨hi.symm.const_mul _, arc_int l s (by rwa [abs_of_pos hr]), hi.const_mul _, eq, ?_⟩
  intro _
  rw [eq, threePieces, threePieces]
  abel

end Audit.A9829
