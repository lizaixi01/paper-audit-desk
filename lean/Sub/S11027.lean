import Audit.A10907
import Audit.A10907s5
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11027

open Audit.A10907 Audit.A10907s5 MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal

private noncomputable def wallis (n : ℕ) :=
  ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2)

private theorem wallisFact (n : ℕ) :
    wallis n = ((2*n).factorial : ℝ) / ((2:ℝ)^(2*n) * (n.factorial : ℝ)^2) := by
  induction n with
  | zero => simp [wallis]
  | succ n ih =>
    have h : wallis (n+1) = wallis n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) :=
      Finset.prod_range_succ _ _
    rw [h, ih, show 2*(n+1) = 2*n+1+1 by omega, pow_succ, pow_succ,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hn := (Nat.cast_pos (α := ℝ)).mpr n.factorial_pos
    field_simp
    ring

private theorem cosWall (n : ℕ) :
    (∫ u in (0:ℝ)..π, Real.cos u ^ (2*n)) = π * wallis n := by
  induction n with
  | zero => simp [wallis]
  | succ n ih =>
    have h : wallis (n+1) = wallis n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) :=
      Finset.prod_range_succ _ _
    rw [show 2*(n+1) = 2*n+2 by omega, integral_cos_pow, ih, h, Real.sin_pi, Real.sin_zero]
    push_cast
    ring

private theorem average (x : ℝ) (f : ℝ → ℝ) (s : ℕ → ℝ) (p : ℝ → ℝ)
    (hf : Continuous f) (hb : ∀ u, |f u| ≤ 1) (hs : ∀ n, |s n| = 1)
    (hm : ∀ n : ℕ, (∫ u in (0:ℝ)..π, f u ^ (2*n)) = π * wallis n)
    (hp : ∀ w, HasSum (fun n : ℕ => s n * w ^ (2*n) / ((2*n).factorial : ℝ)) (p w)) :
    (∫ u in (0:ℝ)..π, p (x * f u)) / π =
      ∑' n : ℕ, s n * (x/2)^(2*n) / (n.factorial : ℝ)^2 := by
  let F : ℕ → ℝ → ℝ := fun n u => s n * (x * f u) ^ (2*n) / ((2*n).factorial : ℝ)
  have H : HasSum (fun n => ∫ u in (0:ℝ)..π, F n u) (∫ u in (0:ℝ)..π, p (x * f u)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
      (fun n _ => |x|^(2*n) / ((2*n).factorial : ℝ))
    · intro n
      exact ((continuous_const.mul ((continuous_const.mul hf).pow _)).div_const _).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun u _ => by
        simp only [F, Real.norm_eq_abs, abs_div, abs_mul, hs, one_mul, abs_pow, Nat.abs_cast]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) (hb u)
    · exact Eventually.of_forall fun _ _ => (Real.hasSum_cosh |x|).summable
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun u _ => hp (x * f u)
  rw [← H.tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro n
  have he : F n = fun u => (s n * x^(2*n) / ((2*n).factorial : ℝ)) * f u ^ (2*n) := by
    ext
    simp only [F,mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, hm n, wallisFact, div_pow]
  have hn := (Nat.cast_pos (α := ℝ)).mpr n.factorial_pos
  have hm' := (Nat.cast_pos (α := ℝ)).mpr (2*n).factorial_pos
  have hpi := Real.pi_pos
  field_simp

private theorem sameBessel (x : ℝ) : besselZero x = ordinaryZero x :=
  average x Real.sin (fun n => (-1)^n) Real.cos Real.continuous_sin Real.abs_sin_le_one
    (by intro n; simp) integral_sin_pow_even Real.hasSum_cos

private theorem atZero : besselZero 0 = 1 := by
  simp [besselZero, Real.pi_ne_zero]

private theorem smallJ (x : ℝ) (hx : 0 < x) : besselZero x ^ 2 < 1 := by
  let f := fun t => Real.cos (x * Real.sin t)
  have hc : Continuous f := by unfold f; fun_prop
  have hl : -π < (∫ u in (0:ℝ)..π, f u) := by
    have hu : (∫ _u in (0:ℝ)..π, (-1:ℝ)) < ∫ u in (0:ℝ)..π, f u := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.pi_pos continuousOn_const hc.continuousOn (fun t _ => Real.neg_one_le_cos _)
      exact ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by norm_num [f]⟩
    simpa using hu
  have hr : (∫ u in (0:ℝ)..π, f u) < π := by
    have hu : (∫ u in (0:ℝ)..π, f u) < ∫ _u in (0:ℝ)..π, (1:ℝ) := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.pi_pos hc.continuousOn continuousOn_const (fun t _ => Real.cos_le_one _)
      let a := min 1 (π / x)
      have ha : 0 < a := lt_min one_pos (by positivity)
      have hb : a ≤ 1 := min_le_left _ _
      have hd := (le_div_iff₀ hx).mp (show a ≤ π / x from min_le_right _ _)
      refine ⟨Real.arcsin a, ⟨Real.arcsin_nonneg.mpr ha.le,
        (Real.arcsin_le_pi_div_two a).trans (by linarith [Real.pi_pos])⟩, ?_⟩
      simp only [f, Real.sin_arcsin (by linarith : (-1:ℝ) ≤ a) hb]
      have hz := Real.strictAntiOn_cos
        (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl, Real.pi_pos.le⟩)
        (show x*a ∈ Set.Icc (0:ℝ) π from ⟨(mul_pos hx ha).le, by linarith⟩) (mul_pos hx ha)
      simpa using hz
    simpa using hu
  have l : -1 < besselZero x := (lt_div_iff₀ Real.pi_pos).mpr (by rw [neg_one_mul]; exact hl)
  have r : besselZero x < 1 := (div_lt_iff₀ Real.pi_pos).mpr (by rw [one_mul]; exact hr)
  nlinarith


private def splitSamples {N : ℕ} (z : Fin N → ℝ × ℝ) : Samples N :=
  fun k => if k.2 then (z k.1).2 else (z k.1).1

private noncomputable def noisePairs (N : ℕ) : Measure (Fin N → ℝ × ℝ) :=
  Measure.pi (fun _ => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))

private theorem splitLaw (N : ℕ) :
    MeasurePreserving (@splitSamples N) (noisePairs N) (sourceLaw N) := by
  have hm : Measurable (@splitSamples N) := by
    apply Measurable.of_eval
    rintro ⟨i,b⟩
    cases b
    · exact (measurable_pi_apply i).fst
    · exact (measurable_pi_apply i).snd
  refine ⟨hm, Eq.symm ?_⟩
  unfold sourceLaw
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (@splitSamples N) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (s (i,false)) ×ˢ (s (i,true)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h i
      exact ⟨h (i,false),h (i,true)⟩
    · rintro h ⟨i,b⟩
      cases b
      · exact (h i).1
      · exact (h i).2
  rw [he, noisePairs, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp [Measure.prod_prod, mul_comm]

private theorem samePort (n : ℕ) (W : ℝ) (i : Fin (n+1)) :
    portCoeff W i.succ = portCorr (n+1) W i := by
  simp only [portCorr, portCoeff, Fin.succ_ne_zero, ite_false, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, sameBessel]
  congr 1
  ring

private theorem ampMeas {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ) :
    Measurable (channelAmp σ μ) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  all_goals
    simp only [channelAmp, Fin.cases_zero, Fin.cases_succ]
    fun_prop

private theorem sameAmp {n : ℕ} (σ W : ℝ) (hs : 0 < σ) :
    channelAmp σ (portCorr (n+1) W) ∘ splitSamples = @envelope n σ W := by
  funext z i
  have he (a b : ℝ) : σ * Real.sqrt (a^2+b^2) =
      Real.sqrt ((σ*a)^2 + (σ*b)^2) := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [channelAmp, envelope, splitSamples, portCoeff, he]
  · simp only [Function.comp_apply, channelAmp, Fin.cases_succ, envelope, samePort]
    exact he _ _

private theorem sameLaw (n : ℕ) (σ W : ℝ) (hs : 0 < σ) :
    ampLaw σ (portCorr (n+1) W) = (sampleLaw n).map (envelope σ W) := by
  rw [ampLaw, ← (splitLaw (n+2)).map_eq, Measure.map_map (ampMeas _ _) (splitLaw _).measurable,
    sameAmp σ W hs]
  rfl


private theorem corrRange (n : ℕ) {W : ℝ} (hW : 0 < W) (i : Fin (n+1)) :
    portCorr (n+1) W i ^ 2 < 1 := by
  apply smallJ
  positivity



private noncomputable def riced (a r : ℝ) : ℝ :=
  r * Real.exp (-(r^2+a^2)/2) * besselI0 (a*r)

private theorem angleMass (x : ℝ) :
    (∫ θ in (-π)..π, Real.exp (x * Real.cos θ)) = 2 * π * besselI0 x := by
  let f := fun θ => Real.exp (x * Real.cos θ)
  have hm : Continuous f := by unfold f; fun_prop
  have he : (∫ θ in (-π)..0, f θ) = ∫ θ in (0:ℝ)..π, f θ := by
    simpa only [f,Real.cos_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=π) f).symm
  change (∫ θ in (-π)..π, f θ) = 2 * π * ((∫ θ in (0:ℝ)..π, f θ) / π)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (-π) 0) (hm.intervalIntegrable _ π),he]
  have := Real.pi_pos
  field_simp
  ring

private theorem riceAngle (a r θ : ℝ) (hr : 0 < r) :
    ENNReal.ofReal r * (gaussianPDF a 1 (r*Real.cos θ) * gaussianPDF 0 1 (r*Real.sin θ)) =
    ENNReal.ofReal ((r * Real.exp (-(r^2+a^2)/2) / (2*π)) * Real.exp (a*r*Real.cos θ)) := by
  have hs : (r * Real.cos θ-a)^2 + (r * Real.sin θ)^2 = (r^2+a^2)-2*a*r*Real.cos θ := by
    nlinarith [congrArg (fun z => r^2*z) (Real.cos_sq_add_sin_sq θ)]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hr.le]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← add_div, ← neg_add, hs,
    show -((r^2+a^2)-2*a*r*Real.cos θ)/2 = -(r^2+a^2)/2 + a*r*Real.cos θ by ring,Real.exp_add]
  ring

private theorem ricePart (a r : ℝ) (hr : 0 < r) :
    (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r * (gaussianPDF a 1 (r*Real.cos θ) *
      gaussianPDF 0 1 (r*Real.sin θ))) = ENNReal.ofReal (riced a r) := by
  let f := fun θ => r * Real.exp (-(r^2+a^2)/2) / (2*π) * Real.exp (a*r*Real.cos θ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Set.Ioo (-π) π) := hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioo (-π) π)] f := by
    apply ae_of_all
    intro t
    simp only [Pi.zero_apply, f]
    positivity
  simp_rw [fun θ => riceAngle a r θ hr]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  congr 1
  dsimp only [f,riced]
  rw [intervalIntegral.integral_const_mul,angleMass]
  have := Real.pi_pos
  field_simp

private theorem fullRice (a : ℝ) :
    (∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (riced a r)) = 1 := by
  have mg := measurable_gaussianPDF a 1
  have mh := measurable_gaussianPDF 0 1
  have h : (∫⁻ _p, (1:ℝ≥0∞) ∂(gaussianReal a 1).prod (gaussianReal 0 1)) = 1 := by
    simp
  refine Eq.trans ?_ h
  symm
  rw [gaussianReal_of_var_ne_zero a one_ne_zero,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity mg mh,
      ← Measure.volume_eq_prod, lintegral_withDensity_eq_lintegral_mul _
        (f := fun z : ℝ × ℝ => gaussianPDF a 1 z.1 * gaussianPDF 0 1 z.2)
        (g := fun _ => (1:ℝ≥0∞)) (by fun_prop) measurable_const,
      ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [Pi.mul_apply,mul_one,polarCoord_symm_apply,smul_eq_mul]
    exact ricePart a r hr
  · apply Measurable.aemeasurable
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul]
    fun_prop

private theorem riceMass (a : ℝ) :
    (∫ r in Set.Ioi (0:ℝ), riced a r) = 1 := by
  have hi : Continuous besselI0 := by
    unfold besselI0
    fun_prop
  have hc : Continuous (riced a) := by unfold riced; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] riced a := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    change 0 ≤ r * Real.exp (-(r^2+a^2)/2) * besselI0 (a*r)
    have hp : 0 < r := hr
    refine mul_nonneg (by positivity) (div_nonneg ?_ Real.pi_pos.le)
    exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae hn hc.aestronglyMeasurable,fullRice,ENNReal.toReal_one]

private theorem marcumConn (a b : ℝ) (hb : 0 ≤ b) :
    marcum a b = marcumOne a b := by
  have hi : IntegrableOn (riced a) (Set.Ioi (0:ℝ)) := by
    by_contra hn
    have hh := riceMass a
    rw [integral_undef hn] at hh
    exact zero_ne_one hh
  have h := riceMass a
  have hd : Disjoint (Set.Ioc 0 b) (Set.Ioi b) :=
    Set.disjoint_left.mpr (fun _ ha hb' => not_lt.mpr ha.2 hb')
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb, setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hb)),
    ← intervalIntegral.integral_of_le hb] at h
  change 1 - (∫ x in (0:ℝ)..b, riced a x) = ∫ x in Set.Ioi b, riced a x
  exact sub_eq_iff_eq_add'.mpr h.symm



private noncomputable def varHalf (σ : ℝ) : ℝ≥0 :=
  (NNReal.mk (σ^2) (sq_nonneg _)) * (1/2)

private noncomputable def radial (p : ℝ × ℝ) := Real.sqrt (p.1^2 + p.2^2)

private noncomputable def rayFactor (σ r : ℝ) :=
  2*r / σ^2 * Real.exp (-(r^2)/σ^2)

private theorem pairProd (σ : ℝ) (hs : 0 < σ) (u v : ℝ) :
    gaussianPDF 0 (varHalf σ) u * gaussianPDF 0 (varHalf σ) v =
    ENNReal.ofReal ((π * σ^2)⁻¹ * Real.exp (-(u^2+v^2)/σ^2)) := by
  have hv : ((varHalf σ : ℝ≥0) : ℝ) = σ^2 * (1/2) := by simp [varHalf]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, hv, show 2*π*(σ^2*(1/2)) = π*σ^2 by ring,
    show 2*(σ^2*(1/2)) = σ^2 by ring]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← add_div, ← neg_add]

private theorem gaussCircle (σ : ℝ) (hs : 0 < σ) (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    radial (r * Real.cos θ,r * Real.sin θ) = r ∧
    ENNReal.ofReal r * (gaussianPDF 0 (varHalf σ) (r * Real.cos θ) *
      gaussianPDF 0 (varHalf σ) (r * Real.sin θ)) =
      ENNReal.ofReal (r * ((π * σ^2)⁻¹ * Real.exp (-(r^2)/σ^2))) := by
  have hi : (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨by simp only [radial, hi, Real.sqrt_sq hr.le], ?_⟩
  rw [pairProd σ hs, hi, ENNReal.ofReal_mul hr.le]


private theorem polarDensity (σ : ℝ) (hs : 0 < σ)
    (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ p, F (radial p) ∂(gaussianReal 0 (varHalf σ)).prod (gaussianReal 0 (varHalf σ))) =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (rayFactor σ r) * F r := by
  have hv : varHalf σ ≠ 0 := by
    have hpos : 0 < ((varHalf σ : ℝ≥0) : ℝ) := by simp only [varHalf,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]; positivity
    exact ne_of_gt hpos
  let g := gaussianPDF 0 (varHalf σ)
  have mg : Measurable g := measurable_gaussianPDF _ _
  have mr : Measurable radial := by unfold radial; fun_prop
  rw [gaussianReal_of_var_ne_zero _ hv, prod_withDensity mg mg, ← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : ℝ × ℝ => g z.1 * g z.2) (g := fun z => F (radial z))
      (by fun_prop) (by fun_prop),
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp : 0 < r := hr
    have he : (fun θ => ENNReal.ofReal r • ((g (r * Real.cos θ) * g (r * Real.sin θ)) *
        F (radial (r * Real.cos θ, r * Real.sin θ)))) =
        (fun _ : ℝ => ENNReal.ofReal (r * ((π * σ^2)⁻¹ * Real.exp (-(r^2)/σ^2))) * F r) := by
      funext θ
      obtain ⟨e₁,e₂⟩ := gaussCircle σ hs r hp θ
      change ENNReal.ofReal r * (_ * F _) = _
      rw [e₁, ← mul_assoc, e₂]
    change (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • ((g (r * Real.cos θ) * g (r * Real.sin θ)) *
      F (radial (r * Real.cos θ, r * Real.sin θ)))) = _
    rw [he, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold rayFactor
    have hπ := Real.pi_pos
    field_simp
    ring
  · apply Measurable.aemeasurable
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul]
    fun_prop

private theorem pairRad (σ : ℝ) (hs : 0 < σ)
    (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ p, F (σ * radial p) ∂(gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))) =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (rayFactor σ r) * F r := by
  have mp : MeasurePreserving (fun x : ℝ => σ * x) (gaussianReal 0 (1/2))
      (gaussianReal 0 (varHalf σ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    rfl
  have mr : Measurable (fun z => F (radial z)) := by unfold radial; fun_prop
  have he := (mp.prod mp).lintegral_comp mr
  have hsc (z : ℝ × ℝ) :
      radial (Prod.map (fun x => σ*x) (fun x => σ*x) z) = σ * radial z := by
    simp only [Prod.map_fst, Prod.map_snd, radial, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hs.le]
  simp only [hsc] at he
  exact he.trans (polarDensity σ hs F hf)




private noncomputable def Zpair := (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))

private theorem radiusCDF (u : ℝ) (hu : 0 ≤ u) :
    (Zpair {x | radial x < u}).toReal =
      ∫ t in (0:ℝ)..(u^2), Real.exp (-t) := by
  let F := Set.indicator (Set.Iio u) (fun _ : ℝ => (1:ℝ≥0∞))
  have mf : Measurable F := measurable_const.indicator measurableSet_Iio
  have mp : MeasurableSet {x | radial x < u} :=
    measurableSet_lt (by unfold radial; fun_prop) measurable_const
  have hp : Zpair {x | radial x < u} = ∫⁻ x, F (1 * radial x) ∂Zpair := by
    rw [← setLIntegral_one,← lintegral_indicator mp]
    apply lintegral_congr
    intro x
    simp [F,Set.indicator]
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 u) : HasDerivAt (fun r => r^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have d := intervalIntegral.integral_comp_mul_deriv hd (by fun_prop)
    (show Continuous (fun t : ℝ => Real.exp (-t)) by fun_prop)
  have di : (∫ t in (0:ℝ)..(u^2), Real.exp (-t)) =
      ∫ r in (0:ℝ)..u, rayFactor 1 r := by
    simpa [Function.comp_def,rayFactor,mul_comm] using d.symm
  have nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 u)] rayFactor 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r h
    have : 0 < r := h.1
    change 0 ≤ rayFactor 1 r
    unfold rayFactor
    positivity
  have mc : Continuous (rayFactor 1) := by unfold rayFactor;fun_prop
  rw [hp,di, intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae nonneg mc.aestronglyMeasurable]
  unfold Zpair
  rw [pairRad 1 one_pos F mf]
  have hI := setLIntegral_indicator (μ := volume) (t:=Set.Ioi (0:ℝ))
      (measurableSet_Iio (a:=u)) (fun r => ENNReal.ofReal (rayFactor 1 r))
  rw [Set.inter_comm,Set.Ioi_inter_Iio] at hI
  rw [← hI]
  congr 1
  apply lintegral_congr
  intro r
  by_cases h : r ∈ Set.Iio u <;> simp [F, h]

private noncomputable def belowAll {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ)
    (r : Fin (n+1) → ℝ) := (ampLaw σ μ).real {x | ∀ k, x k < r k}

private theorem sameEvent {n : ℕ} (μ : Fin n → ℝ) {σ Θ γ : ℝ}
    (hs : 0 < σ) (hΘ : 0 < Θ) (_hg : 0 ≤ γ) :
    outage σ Θ γ μ = belowAll σ μ (fun _ => Real.sqrt (γ/Θ)) := by
  let S := {x : Fin (n+1) → ℝ | ∀ k, (x k)^2 * Θ < γ}
  let R := {x : Fin (n+1) → ℝ | ∀ k, x k < Real.sqrt (γ/Θ)}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ k, {x | (x k)^2 * Θ < γ} by ext; simp [S]]
    exact MeasurableSet.iInter fun k => measurableSet_lt (by fun_prop) measurable_const
  have hR : MeasurableSet R := by
    rw [show R = ⋂ k, {x | x k < Real.sqrt (γ/Θ)} by ext; simp [R]]
    exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_pi_apply k) measurable_const
  have hpre : (channelAmp σ μ) ⁻¹' S = (channelAmp σ μ) ⁻¹' R := by
    ext z
    simp only [Set.mem_preimage,S,R,Set.mem_ofPred_eq]
    apply forall_congr'
    intro i
    have hx : 0 ≤ channelAmp σ μ z i := mul_nonneg hs.le (Real.sqrt_nonneg _)
    rw [← lt_div_iff₀ hΘ, Real.lt_sqrt hx]
  change ((ampLaw σ μ) S).toReal = ((ampLaw σ μ) R).toReal
  rw [ampLaw,Measure.map_apply (ampMeas _ _) hS, Measure.map_apply (ampMeas _ _) hR,hpre]

private theorem commonCDF {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ)
    (hm : ∀ i, μ i = 1) (r : Fin (n+1) → ℝ) (u : ℝ)
    (hu : ∀ x, x < u ↔ ∀ i, σ*x < r i) :
    belowAll σ μ r = (Zpair {x | radial x < u}).toReal := by
  let S := {x : Fin (n+1) → ℝ | ∀ i, x i < r i}
  have mS : MeasurableSet S := by
    rw [show S = ⋂ i, {x | x i < r i} by ext; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  have mB : MeasurableSet {x | radial x < u} :=
    measurableSet_lt (by unfold radial;fun_prop) measurable_const
  have he (z : Fin (n+1) → ℝ × ℝ) (i : Fin (n+1)) :
      channelAmp σ μ (splitSamples z) i = σ * radial (z 0) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [channelAmp,splitSamples,radial,hm]
  have hep : MeasurePreserving (fun z : Fin (n+1) → ℝ × ℝ => z 0) (noisePairs (n+1)) Zpair :=
    measurePreserving_eval (fun _ : Fin (n+1) =>
      (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))) 0
  have eset : (channelAmp σ μ ∘ splitSamples) ⁻¹' S =
      (fun z : Fin (n+1) → ℝ × ℝ => z 0) ⁻¹' {x | radial x < u} := by
    ext z
    simp only [S,Set.mem_preimage,Set.mem_ofPred,Function.comp_apply,he]
    exact (hu _).symm
  change ((ampLaw σ μ) S).toReal = _
  rw [ampLaw,← (splitLaw (n+1)).map_eq,Measure.map_map (ampMeas _ _) (splitLaw _).measurable,
    Measure.map_apply ((ampMeas _ _).comp (splitLaw _).measurable) mS,eset,
    hep.measure_preimage mB.nullMeasurableSet]

private theorem sameAtOne {n : ℕ} (μ : Fin n → ℝ)
    (hm : ∀ i, μ i = 1) {σ Θ γ : ℝ}
    (hs : 0 < σ) (hΘ : 0 < Θ) (hg : 0 ≤ γ) :
    outage σ Θ γ μ = 1 - Real.exp (-(γ/(σ^2*Θ))) := by
  let q := γ/(σ^2*Θ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hu : Real.sqrt q = Real.sqrt (γ/Θ) / σ := by
    rw [show q = γ/Θ/σ^2 by unfold q; field_simp,
      Real.sqrt_div (div_nonneg hg hΘ.le),Real.sqrt_sq hs.le]
  have hx (x : ℝ) : x < Real.sqrt q ↔ ∀ _ : Fin (n+1), σ*x < Real.sqrt (γ/Θ) := by
    rw [hu,lt_div_iff₀ hs,mul_comm]
    exact ⟨fun h _ => h,fun h => h 0⟩
  rw [sameEvent μ hs hΘ hg,commonCDF σ μ hm _ _ hx,
    radiusCDF _ (Real.sqrt_nonneg _),Real.sq_sqrt hq]
  change (∫ t in (0:ℝ)..q, Real.exp (-t)) = 1 - Real.exp (-q)
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) q, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x :=
    fun x _ => by simpa [Pi.neg_def] using ((hasDerivAt_id' x).neg.exp.neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

private theorem corr1 (W : ℝ) :
    portCoeff (n:=0) W (1 : Fin 2) = portCorr 1 W 0 := samePort 0 W 0

private theorem rhsTwo (W q : ℝ) (hw : 0 < W) :
    (let m := portCorr 1 W 0
     if m^2 = 1 then 1 - Real.exp (-q)
     else
       let a := Real.sqrt (2/(1-m^2))*Real.sqrt q
       let b := Real.sqrt (2*m^2/(1-m^2))*Real.sqrt q
       1 - Real.exp (-q) - Real.exp (-q)*(marcum a b - marcum b a)) =
      twoPortRhs (portCoeff (n:=0) W (1 : Fin 2)) q := by
  simp only [corr1,ite_eq_right (corrRange 0 hw 0).ne,twoPortRhs]
  rw [marcumConn _ _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      marcumConn _ _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

theorem solution : Audit.A10907.claim_5 ↔ Audit.A10907s5.claim_1 := by
  constructor
  · intro h σ W Θ γ hs hw hΘ hg
    have e := h W σ Θ γ hw.le hs hΘ hg
    rw [sameEvent _ hs hΘ hg,belowAll,measureReal_def,sameLaw 0 σ W hs] at e
    exact e.trans (rhsTwo W (γ/(σ^2*Θ)) hw)
  · intro h W σ Θ γ hw hs hΘ hg
    by_cases hW : W = 0
    · have h0 (i : Fin 1) : portCorr 1 W i = 1 := by simp [hW,portCorr,atZero]
      simpa only [h0,one_pow,ite_true] using sameAtOne _ h0 hs hΘ hg
    have hp := lt_of_le_of_ne hw (Ne.symm hW)
    rw [sameEvent _ hs hΘ hg,belowAll,measureReal_def,sameLaw 0 σ W hs]
    exact (h σ W Θ γ hs hp hΘ hg).trans (rhsTwo W (γ/(σ^2*Θ)) hp).symm

end Sub.S11027
