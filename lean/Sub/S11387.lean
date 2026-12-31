import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Audit.A11319
import Audit.A11319s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11387

open MeasureTheory

noncomputable def scDen (w : ℂ) (t : ℝ) : ℂ := 1 + 2*w*(Real.cos t : ℂ) + w^2

noncomputable def scWave (k : ℕ) (t : ℝ) : ℂ := (Real.sin ((k : ℝ)*t) : ℂ)

noncomputable def scTerm (w : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (Real.sin t : ℂ) * (scWave (n+1) t + w * scWave n t) / scDen w t

noncomputable def scJ (w : ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..Real.pi, scTerm w n t

noncomputable def scIntegral (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) : ℝ) : ℂ) / ((x : ℂ) - z)

theorem scDenLower {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    (1 - ‖w‖)^2 ≤ ‖scDen w t‖ := by
  let u := Complex.exp ((t : ℂ) * Complex.I)
  let v := Complex.exp (-(t : ℂ) * Complex.I)
  have huv : u * v = 1 := by
    unfold u v
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hfactor : scDen w t = (1 + w*u) * (1 + w*v) := by
    rw [scDen, Complex.ofReal_cos, Complex.cos]
    change 1 + 2*w*((u + v) / 2) + w^2 = _
    calc
      _ = 1 + w*(u + v) + w^2*(u*v) := by rw [huv]; ring
      _ = _ := by ring
  have hl (z : ℂ) (hz : ‖z‖ = 1) : 1 - ‖w‖ ≤ ‖1 + w*z‖ := by
    simpa only [norm_one, norm_neg, norm_mul, hz, mul_one, sub_neg_eq_add] using
      norm_sub_norm_le (1 : ℂ) (-(w*z))
  rw [hfactor, norm_mul, sq]
  exact mul_le_mul (hl u (Complex.norm_exp_ofReal_mul_I t))
    (hl v (by unfold v; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]))
    (sub_nonneg.mpr hw.le) (norm_nonneg _)

theorem scDenNonzero {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) : scDen w t ≠ 0 := by
  exact norm_pos_iff.mp ((pow_pos (sub_pos.mpr hw) 2).trans_le (scDenLower hw t))

theorem scTermBound {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖scJ w n‖ ≤ C := by
  refine ⟨((1 + ‖w‖) / (1 - ‖w‖)^2) * |Real.pi - 0|, ?_⟩
  intro n
  unfold scJ
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  have hs (x : ℝ) : ‖(Real.sin x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one x
  have ha (k : ℕ) : ‖scWave k t‖ ≤ 1 := hs ((k : ℝ) * t)
  rw [scTerm, norm_div, norm_mul]
  refine div_le_div₀ (add_nonneg zero_le_one (norm_nonneg w)) ?_
    (pow_pos (sub_pos.mpr hw) 2) (scDenLower hw t)
  calc
    _ ≤ 1 * (1 + ‖w‖ * 1) := by
      refine mul_le_mul (hs t) ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_one
      rw [norm_mul]
      exact add_le_add (ha (n+1)) (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg w))
    _ = _ := by rw [one_mul, mul_one]

theorem scStepWave (n : ℕ) (t : ℝ) :
    scWave (n+1+1) t = 2 * (Real.cos t : ℂ) * scWave (n+1) t - scWave n t := by
  unfold scWave
  norm_cast
  rw [show (↑(n+1+1 : ℕ) : ℝ) * t = ↑(n+1 : ℕ) * t + t by push_cast; ring,
      show (n : ℝ) * t = ↑(n+1 : ℕ) * t - t by push_cast; ring,
      Real.sin_add, Real.sin_sub]
  ring

theorem scStepPoint {w : ℂ} (hn : ∀ t : ℝ, scDen w t ≠ 0) (n : ℕ) (t : ℝ) :
    scTerm w n t + w * scTerm w (n+1) t =
      ((Real.sin t * Real.sin (↑(n+1 : ℕ) * t) : ℝ) : ℂ) := by
  unfold scTerm
  rw [scStepWave, ← mul_div_assoc, ← add_div, div_eq_iff (hn t), Complex.ofReal_mul]
  unfold scWave scDen
  ring

theorem scStepCos (k : ℕ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (Nat.cast_ne_zero.mpr hk),
    integral_cos, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, sub_zero, smul_zero]

theorem scStepOrth (n : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.sin (↑(n+1 : ℕ) * t)) =
      if n = 0 then Real.pi / 2 else 0 := by
  by_cases hz : n = 0
  · subst n
    simp [← sq, integral_sin_sq]
  rw [ite_eq_right hz]
  have hi (k : ℕ) : IntervalIntegrable (fun t => Real.cos ((k : ℝ) * t)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  calc
    _ = ∫ t in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * t) - Real.cos (↑(n+1+1 : ℕ) * t)) / 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show (↑(n+1+1 : ℕ) : ℝ) * t = ↑(n+1 : ℕ) * t + t by push_cast; ring,
          show (n : ℝ) * t = ↑(n+1 : ℕ) * t - t by push_cast; ring,
          Real.cos_add, Real.cos_sub]
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi n) (hi (n+1+1)),
        scStepCos n hz, scStepCos (n+1+1) (Nat.succ_ne_zero _), sub_zero, zero_div]

theorem scStep {w : ℂ} (hn : ∀ t : ℝ, scDen w t ≠ 0) (n : ℕ) :
    scJ w n + w * scJ w (n+1) = if n = 0 then (Real.pi : ℂ) / 2 else 0 := by
  have hi (k : ℕ) : IntervalIntegrable (scTerm w k) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    unfold scTerm
    apply Continuous.div _ _ hn
    · unfold scWave
      fun_prop
    · unfold scDen
      fun_prop
  unfold scJ
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi n) ((hi (n+1)).const_mul w)]
  simp_rw [scStepPoint hn n]
  rw [intervalIntegral.integral_ofReal, scStepOrth]
  split <;> simp

theorem scChange {w : ℂ} (hw : w ≠ 0) (hn : ∀ t : ℝ, scDen w t ≠ 0) :
    scIntegral (-(w+w⁻¹)) = 2 * w / (Real.pi : ℂ) * scJ w 0 := by
  let g (x : ℝ) : ℂ :=
    ((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) : ℝ) : ℂ) / ((x : ℂ) - -(w+w⁻¹))
  have hs : Function.support g ⊆ Set.Ioc (-2 : ℝ) 2 := by
    intro x hx
    have hp : 0 < 4 - x^2 := by
      by_contra! h
      exact hx (by simp [g, max_eq_left h])
    obtain ⟨hl, hr⟩ := abs_lt_of_sq_lt_sq' (a := x) (b := 2) (by linarith) zero_le_two
    exact ⟨hl, hr.le⟩
  let f (t : ℝ) := 2 * Real.cos t
  have hd (t : ℝ) : (f t : ℂ) - -(w+w⁻¹) = scDen w t / w := by
    apply (eq_div_iff hw).2
    rw [sub_neg_eq_add, add_mul, add_mul, inv_mul_cancel₀ hw]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_ofNat, scDen]
    ring
  have hg : ContinuousOn g (f '' Set.uIcc 0 Real.pi) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.max (continuous_const.sub (continuous_id.pow 2))).sqrt.div_const
          (2 * Real.pi))).continuousOn
    · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
    · rintro _ ⟨t, _, rfl⟩
      rw [hd]
      exact div_ne_zero (hn t) hw
  have hsub := intervalIntegral.integral_deriv_smul_comp'
    (f := f) (f' := fun t => 2 * -Real.sin t) (a := 0) (b := Real.pi) (g := g)
    (fun t _ => (Real.hasDerivAt_cos t).const_mul 2)
    (continuous_const.mul Real.continuous_sin.neg).continuousOn hg
  rw [show f 0 = 2 by simp [f], show f Real.pi = -2 by simp [f]] at hsub
  change (∫ x : ℝ, g x) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_symm 2 (-2), ← hsub, ← intervalIntegral.integral_neg,
    scJ, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hrad : Real.sqrt (max 0 (4 - (f t)^2)) = 2 * Real.sin t := by
    have hsq : 4 - (f t)^2 = (2 * Real.sin t)^2 := by
      dsimp [f]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hsq, max_eq_right (sq_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two hsin)]
  simp only [Function.comp_apply, Complex.real_smul, g]
  rw [hrad, mul_div_mul_left _ _ two_ne_zero, hd, div_div_eq_mul_div]
  simp [scTerm, scWave]
  ring

theorem scClosed {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < 1) :
    scIntegral (-(w+w⁻¹)) = w := by
  have hn := scDenNonzero h
  have he (n : ℕ) : scJ w 1 = (-w)^n * scJ w (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu := scStep hn (n+1)
      rw [ite_eq_right (Nat.succ_ne_zero _)] at hu
      have hx : scJ w (n+1) = -w * scJ w (n+1+1) := by
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left hu
      rw [ih, hx, pow_succ, mul_assoc]
  obtain ⟨C,hC⟩ := scTermBound h
  have hzero : scJ w 1 = 0 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) h).mul_const C
    rw [zero_mul] at ht
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto' ht
    intro n
    rw [he n, norm_mul, norm_pow, norm_neg]
    exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
  have hz := scStep hn 0
  rw [ite_eq_left rfl, hzero, mul_zero, add_zero] at hz
  rw [scChange hw hn, hz]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem scPhiIm (w : ℂ) :
    (-(w+w⁻¹)).im = ((‖w‖^2)⁻¹ - 1) * w.im := by
  rw [Complex.neg_im, Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq,
    div_eq_mul_inv]
  ring

theorem scPhiIff {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < 1) :
    0 < (-(w+w⁻¹)).im ↔ 0 < w.im := by
  rw [scPhiIm]
  apply mul_pos_iff_of_pos_left
  exact sub_pos.mpr ((one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hw) 2)).mpr
    ((sq_lt_one_iff₀ (norm_nonneg w)).mpr h))

theorem scPhi {w : ℂ} (hi : 0 < w.im) (h : ‖w‖ < 1) :
    0 < (-(w+w⁻¹)).im := by
  have hw : w ≠ 0 := by
    intro he
    simp [he] at hi
  exact (scPhiIff hw h).mpr hi

theorem scPreimage {z : ℂ} (hz : 0 < z.im) :
    ∃ w : ℂ, 0 < w.im ∧ ‖w‖ < 1 ∧ -(w+w⁻¹) = z := by
  let r := (z^2 - 4) ^ ((2 : ℂ)⁻¹)
  have hr : r^2 = z^2 - 4 := Complex.cpow_ofNat_inv_pow _ 2
  let w := (r - z) / 2
  have hpoly : w^2 + z*w + 1 = 0 := by
    calc
      _ = (r^2 - (z^2 - 4)) / 4 := by unfold w; ring
      _ = 0 := by rw [hr, sub_self, zero_div]
  have hw : w ≠ 0 := by
    intro he
    simp [he] at hpoly
  have heq : -(w+w⁻¹) = z := by
    apply mul_right_cancel₀ hw
    rw [neg_mul, add_mul, inv_mul_cancel₀ hw]
    calc
      _ = -(w^2 + z*w + 1) + z*w := by ring
      _ = z*w := by rw [hpoly, neg_zero, zero_add]
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · refine ⟨w, (scPhiIff hw h).mp ?_, h, heq⟩
    rw [heq]
    exact hz
  · rw [← heq, scPhiIm, h] at hz
    simp at hz
  · have ha : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have hb : -(w⁻¹ + (w⁻¹)⁻¹) = z := by rw [inv_inv, add_comm, heq]
    refine ⟨w⁻¹, (scPhiIff (inv_ne_zero hw) ha).mp ?_, ha, hb⟩
    rw [hb]
    exact hz

noncomputable def scKMKernel (z : ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) : ℝ) : ℂ) / ((x : ℂ) - z)

theorem scKMeval (z a : ℂ) (hz : ∀ x ∈ Set.Icc (-2 : ℝ) 2, (x : ℂ) - z ≠ 0) :
    IntegrableOn (fun x => a * scKMKernel z x) (Set.Icc (-2 : ℝ) 2) ∧
    (∫ x : ℝ in Set.Icc (-2 : ℝ) 2, a * scKMKernel z x) = a * scIntegral z := by
  constructor
  · apply ContinuousOn.integrableOn_Icc
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ hz)
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.max (continuous_const.sub (continuous_id.pow 2))).sqrt.div_const
          (2 * Real.pi))).continuousOn
    · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
  · rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    intro x hx
    have h : 4 - x^2 ≤ 0 := by
      by_contra! h
      obtain ⟨hl, hr⟩ := abs_lt_of_sq_lt_sq' (a := x) (b := 2) (by linarith) zero_le_two
      exact hx ⟨hl.le, hr.le⟩
    simp [scKMKernel, max_eq_left h]

theorem scKMsplit (d c z x r : ℂ) (hd : d ≠ 0) (hb : d - 1 ≠ 0) (hc : c ≠ 0)
    (hc2 : c^2 = d^2 / (d - 1)) (hz : x - z ≠ 0)
    (hm : x - -c ≠ 0) (hp : x - c ≠ 0) :
    (c^2 - z^2) * (r / (1 + 1 / (d - 1) - x^2 / d) / (x - z)) =
      d * (r / (x - z)) + ((z-c)*d/(2*c)) * (r / (x - -c)) -
        ((z+c)*d/(2*c)) * (r / (x - c)) := by
  have hden : 1 + 1 / (d - 1) - x^2 / d = (c^2 - x^2) / d := by
    rw [hc2]
    field_simp
    ring
  rw [hden, show c^2 - x^2 = -((x - -c) * (x - c)) by ring]
  field_simp
  ring

theorem scKMint (d : ℕ) (c : ℝ) (z : ℂ) (hd : (d : ℂ) ≠ 0) (hb : (d : ℂ) - 1 ≠ 0)
    (hc : 2 < c) (hc2 : (c : ℂ)^2 = (d : ℂ)^2 / ((d : ℂ) - 1)) (hz : 0 < z.im) :
    ((c : ℂ)^2 - z^2) * (∫ x : ℝ in Set.Icc (-2 : ℝ) 2,
        (((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) /
          (1 + 1 / ((d : ℝ) - 1) - x^2 / d) : ℝ) : ℂ) / ((x : ℂ) - z))) =
      d * scIntegral z + ((z-c)*d/(2*c)) * scIntegral (-c) -
        ((z+c)*d/(2*c)) * scIntegral c := by
  have h0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hZ (x : ℝ) (_ : x ∈ Set.Icc (-2 : ℝ) 2) : (x : ℂ) - z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    rw [← e, Complex.ofReal_im] at hz
    exact lt_irrefl _ hz
  have hM (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) : (x : ℂ) - -(c : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_neg, sub_ne_zero, Ne, Complex.ofReal_inj]
    linarith [hx.1]
  have hP (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) : (x : ℂ) - c ≠ 0 := by
    exact sub_ne_zero.mpr (fun e => (hx.2.trans_lt hc).ne (Complex.ofReal_inj.mp e))
  obtain ⟨iZ, eZ⟩ := scKMeval z d hZ
  obtain ⟨iM, eM⟩ := scKMeval (-c) ((z-c)*d/(2*c)) hM
  obtain ⟨iP, eP⟩ := scKMeval c ((z+c)*d/(2*c)) hP
  have iZM : IntegrableOn (fun x => d * scKMKernel z x +
      ((z-c)*d/(2*c)) * scKMKernel (-c) x) (Set.Icc (-2 : ℝ) 2) := iZ.add iM
  rw [← integral_const_mul, ← eZ, ← eM, ← eP, ← integral_add iZ iM,
    ← integral_sub iZM iP]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only [scKMKernel, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_pow]
  exact scKMsplit d c z x _ hd hb h0 hc2 (hZ x hx) (hM x hx) (hP x hx)

theorem scKMalgebra (d c z w u K : ℂ) (hw : w ≠ 0) (hb : d - 1 ≠ 0)
    (hc : c ≠ 0) (hc2 : c^2 = d^2 / (d - 1)) (hcu : d * u = c)
    (hz : z = -(w + w⁻¹)) (hne : c^2 - z^2 ≠ 0)
    (he : (c^2 - z^2) * K = d * w + ((z-c)*d/(2*c)) * u - ((z+c)*d/(2*c)) * (-u)) :
    K = w / (1 - w^2 / (d - 1)) := by
  have hsum : (c^2 - z^2) * K = d * w + z := by
    rw [he]
    calc
      _ = d*w + z * (d*u) / c := by field_simp; ring
      _ = _ := by rw [hcu, mul_div_cancel_right₀ _ hc]
  have hfactor : c^2 - z^2 = (d - 1 - (w⁻¹)^2) * (1 - w^2 / (d - 1)) := by
    rw [hc2, hz]
    field_simp
    ring
  rw [hfactor] at hne hsum
  apply (eq_div_iff (right_ne_zero_of_mul hne)).2
  apply mul_left_cancel₀ (left_ne_zero_of_mul hne)
  rw [mul_comm K, ← mul_assoc, hsum, hz]
  field_simp
  ring

theorem scKM {w : ℂ} (hi : 0 < w.im) (h : ‖w‖ < 1) (d : ℕ) (hd : 3 ≤ d) :
    (∫ x : ℝ in Set.Icc (-2 : ℝ) 2,
        (((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) /
          (1 + 1 / ((d : ℝ) - 1) - x^2 / d) : ℝ) : ℂ) / ((x : ℂ) - -(w+w⁻¹)))) =
      w / (1 - w ^ 2 / ((d : ℂ) - 1)) := by
  have hw : w ≠ 0 := by
    intro e
    simp [e] at hi
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hb : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  let s := Real.sqrt ((d : ℝ) - 1)
  have hs2 : s^2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 1 < s := by nlinarith
  have hsp : 0 < s := zero_lt_one.trans hs
  let c := (d : ℝ) / s
  let u : ℂ := ((s⁻¹ : ℝ) : ℂ)
  have hc : 2 < c := by
    apply (lt_div_iff₀ hsp).2
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hc2 : (c : ℂ)^2 = (d : ℂ)^2 / ((d : ℂ) - 1) := by
    have e : c^2 = (d : ℝ)^2 / ((d : ℝ) - 1) := by
      dsimp only [c]
      rw [div_pow, hs2]
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sub, Complex.ofReal_one] using congrArg Complex.ofReal e
  have hcu : (d : ℂ) * u = c := by simp [c, u, div_eq_mul_inv]
  have huc : u + u⁻¹ = c := by
    have e : s⁻¹ + (s⁻¹)⁻¹ = c := by
      rw [inv_inv]
      dsimp [c]
      field_simp
      linarith
    simpa [u] using congrArg Complex.ofReal e
  have hu : ‖u‖ < 1 := by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp)]
    exact inv_lt_one_of_one_lt₀ hs
  have hu0 : u ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hsp.ne')
  have hm := scClosed hu0 hu
  rw [huc] at hm
  have hp := scClosed (neg_ne_zero.mpr hu0) (by rwa [norm_neg])
  rw [inv_neg, ← neg_add, huc, neg_neg] at hp
  have hz := scPhi hi h
  have he := scKMint d c _ hd0 hb hc hc2 hz
  rw [scClosed hw h, hm, hp] at he
  refine scKMalgebra d c _ w u _ hw hb hc0 hc2 hcu rfl ?_ he
  rw [sq_sub_sq]
  apply mul_ne_zero
  · intro e
    have hIm := congrArg Complex.im e
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at hIm
    exact hz.ne' hIm
  · intro e
    have hIm := congrArg Complex.im (sub_eq_zero.mp e)
    rw [Complex.ofReal_im] at hIm
    exact hz.ne hIm

open Audit.A11319 Audit.A11319s49

theorem scDegree49 {p : Params} (h : p.ok) : 3 ≤ p.d := by
  have hw : (8 : ℝ) ≤ p.w := by exact_mod_cast h.2.2.1
  have hs : 2 ≤ Real.sqrt ((p.d : ℝ) - 1) := by
    calc
      (2 : ℝ) ≤ (p.w : ℝ) + 1 := by linarith
      _ ≤ ((p.w : ℝ) + 1) * 2 ^ (2 * p.w + 45) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ _ := h.2.2.2
  have hs' := (Real.le_sqrt' (by norm_num : (0 : ℝ) < 2)).mp hs
  have hd : (3 : ℝ) ≤ p.d := by linarith
  exact_mod_cast hd

theorem scPolar49 (θ r : ℝ) :
    polarC θ r = Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ) := by
  rw [polarC, mul_comm Complex.I]

theorem scDomain49 (p : Params) (N l : ℕ) (w : ℂ) :
    w ∈ domainT p N l ↔ w ∈ domainTilde167 (epsL p N l) := by
  simp only [domainT, domainTilde167, Set.mem_sdiff, Set.mem_ofPred_eq, diskUp,
    upperDisk167, scPolar49, and_comm, and_left_comm, and_assoc]

theorem scSectors49 (d l : ℕ) (ε : ℝ) (w : ℂ) :
    excludedSectors d l ε w ↔ w ∈ sectors167 d l ε := by
  simp only [excludedSectors, sectors167, Set.mem_union, Set.mem_ofPred_eq, or_assoc,
    scPolar49, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_one, add_mul, div_mul_eq_mul_div,
    Complex.exp_add, and_comm, and_left_comm, and_assoc]

theorem scTransfer49
    (hp : ∀ {w : ℂ}, 0 < w.im → ‖w‖ < 1 → 0 < (-(w+w⁻¹)).im)
    (hs : ∀ {z : ℂ}, 0 < z.im → ∃ w : ℂ, 0 < w.im ∧ ‖w‖ < 1 ∧ -(w+w⁻¹) = z)
    (hk : ∀ {w : ℂ}, 0 < w.im → ‖w‖ < 1 → ∀ d : ℕ, 3 ≤ d →
      km d (-(w+w⁻¹)) = w / (1 - w ^ 2 / ((d : ℂ) - 1))) :
    Audit.A11319.claim_49 ↔ Audit.A11319s49.claim_1 := by
  have hsc {w : ℂ} (hi : 0 < w.im) (hu : ‖w‖ < 1) : sc (-(w+w⁻¹)) = w := by
    have hn : w ≠ 0 := fun e => hi.ne' (congrArg Complex.im e)
    exact scClosed hn hu
  have hfactor {p : Params} (ho : p.ok) (l : ℕ) {w : ℂ}
      (hi : 0 < w.im) (hu : ‖w‖ < 1) :
      factorQ p l (-(w+w⁻¹)) = ((p.d : ℂ)-2) / ((p.d : ℂ)-1) *
        w ^ (2*l+1) * (w / (1 - w ^ 2 / ((p.d : ℂ) - 1))) := by
    rw [factorQ, hsc hi hu, hk hi hu p.d (scDegree49 ho), mul_right_comm]
  have hset {p : Params} (ho : p.ok) (N l : ℕ) (w : ℂ) :
      w ∈ lambdaT p N l ↔ w ∈ lambdaTilde167 p.d l (epsL p N l) := by
    constructor
    · rintro ⟨z, ⟨hz, he⟩, rfl⟩
      obtain ⟨u, hi, hu, rfl⟩ := hs hz
      rw [hsc hi hu]
      rw [hfactor ho l hi hu] at he
      exact ⟨⟨hi, hu⟩, he⟩
    · rintro ⟨⟨hi, hu⟩, he⟩
      refine ⟨-(w+w⁻¹), ⟨hp hi hu, ?_⟩, hsc hi hu⟩
      rw [hfactor ho l hi hu]
      exact he
  constructor
  · intro H a ω d δ κ ha hw hδ hδ' hκ hκ' hd
    let p : Params := ⟨a, ω, d, δ, κ⟩
    have ho : p.ok := ⟨⟨ha, hδ, hδ', hκ, hκ'⟩, ha, hw, hd⟩
    obtain ⟨n, hn⟩ := H p ho
    refine ⟨max n (max 3 (d+1)), by omega, ?_⟩
    intro N hN heven
    obtain ⟨hsec, hray⟩ := hn N (by omega) (by omega) (show d < N by omega) heven
    constructor
    · intro l hlo hhi w hw'
      exact (scSectors49 p.d l (epsL p N l) w).mp
        (hsec l ⟨hlo, hhi⟩ w hw'.1 (fun hm => hw'.2 ((hset ho N l w).mp hm)))
    · intro θ hθ hπ
      obtain ⟨l, ⟨hlo, hhi⟩, hl⟩ := hray θ hθ hπ
      refine ⟨l, hlo, hhi, ?_⟩
      rintro w ⟨hdom, t, ht, ht', hwt⟩
      rw [← scPolar49] at hwt
      subst w
      exact (hset ho N l _).mp (hl t ht ht' ((scDomain49 p N l _).mpr hdom))
  · intro H p ho
    obtain ⟨n, _, hn⟩ := H p.a p.w p.d p.δ p.κ ho.1.1 ho.2.2.1 ho.1.2.1
      ho.1.2.2.1 ho.1.2.2.2.1 ho.1.2.2.2.2 ho.2.2.2
    refine ⟨n, ?_⟩
    intro N hN _ _ heven
    obtain ⟨hsec, hray⟩ := hn N hN heven
    constructor
    · intro l hl w hw hm
      exact (scSectors49 p.d l (epsL p N l) w).mpr
        (hsec l hl.1 hl.2 ⟨hw, fun h => hm ((hset ho N l w).mpr h)⟩)
    · intro θ hθ hπ
      obtain ⟨l, hlo, hhi, hl⟩ := hray θ hθ hπ
      refine ⟨l, ⟨hlo, hhi⟩, ?_⟩
      intro t ht ht' hdom
      exact (hset ho N l _).mpr
        (hl ⟨(scDomain49 p N l _).mp hdom, t, ht, ht', scPolar49 θ t⟩)

theorem solution : Audit.A11319.claim_49 ↔ Audit.A11319s49.claim_1 := scTransfer49 (@scPhi) (@scPreimage) (@scKM)

end Sub.S11387
