import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11433

open MeasureTheory ProbabilityTheory

noncomputable def phi (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

abbrev GV (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def restore {n : ℕ} (u : GV n) (p : GV n × ℝ) : GV n :=
  p.1 - ⟪u, p.1⟫ • u + p.2 • u

open MeasureTheory ProbabilityTheory

-- Strict open ball. At equal probability bounds the ball is empty. A strict
-- gap with an infinite endpoint quantile gives all finite radii.
def sm106Ball (σ a b r : ℝ) : Prop :=
  b < a ∧ (a = 1 ∨ b = 0 ∨ r < σ / 2 * (Function.invFun phi a - Function.invFun phi b))

open MeasureTheory ProbabilityTheory

noncomputable def gm {n : ℕ} (σ : ℝ) (a : GV n) : Measure (GV n) :=
  (stdGaussian (GV n)).map (fun z ↦ a + σ • z)

noncomputable def sm106Prob {n : ℕ} (σ : ℝ) (x : GV n) (g : GV n → ℝ) : ℝ :=
  ∫ z, g z ∂gm σ x

open MeasureTheory ProbabilityTheory

-- [REPAIR] IMPLICIT_GUARD: σ is a positive standard deviation. Conditional class probabilities are measurable. Use the open ball with the endpoint conventions stated in sm106Ball.
-- [REPAIR] SAFE_GENERALIZATION: g c z is the fixed conditional class probability at input z (an indicator for deterministic f). No normalization or finite label set is required.
-- [REPAIR] SAFE_GENERALIZATION: Strict victory over every other class gives a unique maximizer. No tie convention away from the stated ball is needed.
def claim_1 : Prop :=
  ∀ (n : ℕ) (Y : Type) (σ : ℝ), 0 < σ →
    ∀ (g : Y → GV n → ℝ), (∀ c, Measurable (g c)) →
      (∀ c z, g c z ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (x : GV n) (A : Y) (a b : ℝ),
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      a ≤ sm106Prob σ x (g A) → b ≤ a →
      (∀ c : Y, c ≠ A → sm106Prob σ x (g c) ≤ b) →
    ∀ δ : GV n, sm106Ball σ a b ‖δ‖ →
      ∀ c : Y, c ≠ A → sm106Prob σ (x + δ) (g c) < sm106Prob σ (x + δ) (g A)

open MeasureTheory ProbabilityTheory

theorem phi_mono : Monotone phi := by
  intro x y hxy
  unfold phi
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

theorem phi_continuous : Continuous phi := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨b, hab⟩ := exists_gt a
  have hi : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Iic b) (gaussianReal 0 1) :=
    (integrable_const _).integrableOn
  unfold phi
  simpa only [setIntegral_one_eq_measureReal] using
    hi.continuousOn_Iic_primitive_Iic.continuousAt (Iic_mem_nhds hab)

theorem scalar_shift (d t : ℝ) :
    (gaussianReal d 1).real (Set.Iic t) = phi (t - d) := by
  have hmap : (gaussianReal 0 1).map (· + d) = gaussianReal d 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  have hpre : (· + d) ⁻¹' Set.Iic t = Set.Iic (t - d) := by
    ext x
    change x + d ≤ t ↔ x ≤ t - d
    rw [le_sub_iff_add_le]
  rw [← hmap, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre]
  rfl

theorem scalar_density_sign (d e x : ℝ) (hd : 0 < d) :
    0 ≤ gaussianPDFReal 0 1 x - Real.exp e * gaussianPDFReal d 1 x ↔
      x ≤ d / 2 - e / d := by
  simp only [sub_nonneg, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm (Real.exp e), ← Real.exp_add, mul_le_mul_iff_right₀ (by positivity),
    Real.exp_le_exp]
  conv_rhs => rw [← mul_le_mul_iff_left₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  constructor <;> intro h <;> linarith only [h]

theorem scalar_measure_integral (m : ℝ) (s : Set ℝ) :
    (gaussianReal m 1).real s = ∫ x in s, gaussianPDFReal m 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m 1))]

theorem scalar_le (d e : ℝ) (hd : 0 < d) (s : Set ℝ) (hs : MeasurableSet s) :
    (gaussianReal 0 1).real s - Real.exp e * (gaussianReal d 1).real s ≤
      phi (d / 2 - e / d) - Real.exp e * phi (-d / 2 - e / d) := by
  let f := fun x => gaussianPDFReal 0 1 x - Real.exp e * gaussianPDFReal d 1 x
  let t := d / 2 - e / d
  have hf : Integrable f := (integrable_gaussianPDFReal 0 1).sub
    ((integrable_gaussianPDFReal d 1).const_mul (Real.exp e))
  have hformula (u : Set ℝ) (hu : MeasurableSet u) :
      (gaussianReal 0 1).real u - Real.exp e * (gaussianReal d 1).real u =
        ∫ x, u.indicator f x := by
    unfold f
    rw [integral_indicator hu, integral_sub (integrable_gaussianPDFReal 0 1).restrict
      ((integrable_gaussianPDFReal d 1).const_mul (Real.exp e)).restrict,
      integral_const_mul, scalar_measure_integral, scalar_measure_integral]
  have hshift : (gaussianReal d 1).real (Set.Iic t) = phi (-d / 2 - e / d) := by
    rw [scalar_shift, show t - d = -d / 2 - e / d by unfold t; ring]
  rw [← hshift]
  change _ ≤ (gaussianReal 0 1).real (Set.Iic t) - _
  rw [hformula s hs, hformula _ measurableSet_Iic]
  apply integral_mono (hf.indicator hs) (hf.indicator measurableSet_Iic)
  intro x
  have hsign : 0 ≤ f x ↔ x ∈ Set.Iic t := scalar_density_sign d e x hd
  by_cases h : x ∈ Set.Iic t
  · rw [Set.indicator_of_mem h]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact hsign.mpr h
  · rw [Set.indicator_of_notMem h]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact le_of_not_ge (mt hsign.mp h)
    · rw [Set.indicator_of_notMem hx]

open MeasureTheory

theorem product_le {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] (c δ : ℝ)
    (h : ∀ s : Set ℝ, MeasurableSet s → ν.real s - c * κ.real s ≤ δ)
    (t : Set (A × ℝ)) (ht : MeasurableSet t) :
    (μ.prod ν).real t - c * (μ.prod κ).real t ≤ δ := by
  have slice (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      (μ.prod ρ).real t = ∫ x, ρ.real (Prod.mk x ⁻¹' t) ∂μ := by
    rw [measureReal_def, Measure.prod_apply ht]
    exact (integral_toReal (measurable_measure_prodMk_left (ν := ρ) ht).aemeasurable
      (ae_of_all μ fun _ => measure_lt_top ρ _)).symm
  have hν := Measure.integrable_measure_prodMk_left ht (measure_ne_top (μ.prod ν) t)
  have hκ := Measure.integrable_measure_prodMk_left ht (measure_ne_top (μ.prod κ) t)
  rw [slice ν, slice κ, ← integral_const_mul, ← integral_sub hν (hκ.const_mul c)]
  calc
    _ ≤ ∫ _ : A, δ ∂μ := integral_mono (hν.sub (hκ.const_mul c)) (integrable_const δ)
      fun x => h (Prod.mk x ⁻¹' t) (ht.preimage measurable_prodMk_left)
    _ = δ := by simp

theorem residual_law {n : ℕ} (u : GV n) (hu : ‖u‖ = 1) :
    ((stdGaussian (GV n)).prod (gaussianReal 0 1)).map (restore u) = stdGaussian (GV n) := by
  have hm : Measurable (restore u) := by
    unfold restore
    fun_prop
  apply Measure.ext_of_charFun
  funext t
  have hi (p : GV n × ℝ) :
      ⟪restore u p, t⟫ = ⟪p.1, t - ⟪u, t⟫ • u⟫ + ⟪u, t⟫ * p.2 := by
    rw [restore, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm u p.1]
    ring
  have hn : ‖t - ⟪u, t⟫ • u‖ ^ 2 = ‖t‖ ^ 2 - ⟪u, t⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm u t]
    ring
  calc
    _ = charFun (stdGaussian (GV n)) (t - ⟪u, t⟫ • u) *
          charFun (gaussianReal 0 1) ⟪u, t⟫ := by
      rw [charFun_apply, charFun_apply, charFun_apply_real,
        integral_map hm.aemeasurable (by fun_prop), ← integral_prod_mul]
      simp only [hi, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
    _ = _ := by
      rw [charFun_stdGaussian, charFun_gaussianReal, charFun_stdGaussian,
        ← Complex.exp_add]
      apply congrArg Complex.exp
      simp only [NNReal.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
        ← Complex.ofReal_pow, hn, Complex.ofReal_sub]
      ring

noncomputable def restoreAt {n : ℕ} (σ : ℝ) (a u : GV n) : GV n × ℝ → GV n :=
  (fun z ↦ a + σ • z) ∘ restore u

theorem restoreAt_meas {n : ℕ} (σ : ℝ) (a u : GV n) :
    Measurable (restoreAt σ a u) := by
  unfold restoreAt restore
  fun_prop

theorem restoreAt_law {n : ℕ} (σ d : ℝ) (a u : GV n) (hu : ‖u‖ = 1) :
    ((stdGaussian (GV n)).prod (gaussianReal d 1)).map (restoreAt σ a u) =
      gm σ (a + σ • (d • u)) := by
  have hprod : (stdGaussian (GV n)).prod (gaussianReal d 1) =
      ((stdGaussian (GV n)).prod (gaussianReal 0 1)).map (Prod.map id (· + d)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      gaussianReal_map_add_const, zero_add]
  have hshift : (restoreAt σ a u) ∘ (Prod.map id (· + d)) =
      (fun z ↦ (a + σ • (d • u)) + σ • z) ∘ restore u := by
    funext p
    change a + σ • (p.1 - ⟪u, p.1⟫ • u + (p.2 + d) • u) =
      (a + σ • (d • u)) + σ • (p.1 - ⟪u, p.1⟫ • u + p.2 • u)
    rw [add_smul, ← add_assoc, smul_add]
    abel
  have hr : Measurable (restore u) := by
    unfold restore
    fun_prop
  unfold gm
  rw [hprod, Measure.map_map (restoreAt_meas _ _ _) (by fun_prop), hshift,
    ← Measure.map_map (by fun_prop) hr, residual_law u hu]

theorem project_law {n : ℕ} (σ d : ℝ) (hσ : 0 < σ) (a u : GV n) (hu : ‖u‖ = 1) :
    (gm σ (a + σ • (d • u))).map (fun y ↦ ⟪u, y - a⟫ / σ) = gaussianReal d 1 := by
  have hp : (fun y ↦ ⟪u, y - a⟫ / σ) ∘ (restoreAt σ a u) = Prod.snd := by
    funext p
    change ⟪u, a + σ • (p.1 - ⟪u, p.1⟫ • u + p.2 • u) - a⟫ / σ = p.2
    rw [add_sub_cancel_left, real_inner_smul_right, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp [hσ.ne']
  rw [← restoreAt_law _ _ _ _ hu, Measure.map_map (by fun_prop) (restoreAt_meas _ _ _),
    hp, Measure.map_snd_prod, measure_univ, one_smul]

theorem gm_pair_axis {n : ℕ} (σ d ε δ : ℝ) (hσ : 0 < σ) (a u : GV n) (hu : ‖u‖ = 1) :
    (∀ S : Set (GV n), MeasurableSet S →
      (gm σ a).real S ≤ Real.exp ε * (gm σ (a + σ • (d • u))).real S + δ) ↔
    (∀ s : Set ℝ, MeasurableSet s →
      (gaussianReal 0 1).real s - Real.exp ε * (gaussianReal d 1).real s ≤ δ) := by
  constructor
  · intro h s hs
    have hp : Measurable (fun y : GV n ↦ ⟪u, y - a⟫ / σ) := by fun_prop
    have hzero := project_law σ 0 hσ a u hu
    simp only [zero_smul, smul_zero, add_zero] at hzero
    rw [← hzero, ← project_law σ d hσ a u hu, map_measureReal_apply hp hs,
      map_measureReal_apply hp hs, sub_le_iff_le_add']
    exact h _ (hs.preimage hp)
  · intro h S hS
    have hzero := restoreAt_law σ 0 a u hu
    simp only [zero_smul, smul_zero, add_zero] at hzero
    have hm := restoreAt_meas σ a u
    rw [← hzero, ← restoreAt_law σ d a u hu, map_measureReal_apply hm hS,
      map_measureReal_apply hm hS, ← sub_le_iff_le_add']
    exact product_le _ _ _ _ _ h _ (hS.preimage hm)

theorem gm_pair {n : ℕ} (σ ε δ : ℝ) (hσ : 0 < σ) (a b : GV n) (hab : a ≠ b) :
    (∀ S : Set (GV n), MeasurableSet S →
      (gm σ a).real S ≤ Real.exp ε * (gm σ b).real S + δ) ↔
    (∀ s : Set ℝ, MeasurableSet s →
      (gaussianReal 0 1).real s -
        Real.exp ε * (gaussianReal (‖a - b‖ / σ) 1).real s ≤ δ) := by
  let u := NormedSpace.normalize (b - a)
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr hab.symm)
  have hb : a + σ • ((‖a - b‖ / σ) • u) = b := by
    unfold u
    rw [smul_smul, mul_div_cancel₀ _ hσ.ne', norm_sub_rev, NormedSpace.norm_smul_normalize]
    abel
  have h := gm_pair_axis σ (‖a - b‖ / σ) ε δ hσ a u hu
  rwa [hb] at h

open MeasureTheory

theorem sm106_layer {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c e : ℝ) (hc : 0 ≤ c)
    (h : ∀ S : Set Ω, MeasurableSet S → μ.real S ≤ c * ν.real S + e)
    (g : Ω → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    (∫ x, g x ∂μ) ≤ c * (∫ x, g x ∂ν) + e := by
  have layer (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ x, g x ∂ρ) = ∫ t in Set.Ioc 0 1, ρ.real {x | t ≤ g x} := by
    have hi : Integrable g ρ := by
      refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ ?_)
      intro x
      simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x
    exact hi.integral_eq_integral_Ioc_meas_le (M := 1) (ae_of_all _ h0) (ae_of_all _ h1)
  have anti (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      Antitone (fun t : ℝ ↦ ρ.real {x | t ≤ g x}) := by
    intro s t hst
    exact measureReal_mono (fun _ hx ↦ hst.trans hx)
  have hi : IntervalIntegrable (fun t : ℝ ↦ μ.real {x | t ≤ g x}) volume 0 1 :=
    (anti μ).intervalIntegrable
  have hj : IntervalIntegrable (fun t : ℝ ↦ c * ν.real {x | t ≤ g x}) volume 0 1 :=
    Antitone.intervalIntegrable (fun _ _ hst ↦ mul_le_mul_of_nonneg_left (anti ν hst) hc)
  have he : IntervalIntegrable (fun _ : ℝ ↦ e) volume 0 1 := intervalIntegrable_const
  rw [layer μ, layer ν]
  calc
    _ ≤ ∫ t in Set.Ioc 0 1, c * ν.real {x | t ≤ g x} + e :=
      integral_mono hi.1 (hj.add he).1 (fun _ ↦ h _ (measurableSet_le measurable_const hg))
    _ = _ := by
      rw [integral_add hj.1 he.1, integral_const_mul, setIntegral_const,
        Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

open MeasureTheory ProbabilityTheory

theorem sm106_gprob {n : ℕ} (σ : ℝ) (x : GV n) : IsProbabilityMeasure (gm σ x) := by
  unfold gm
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

-- Supporting line at a freely chosen normal quantile. Its slope is positive.
theorem sm106_line {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (x y : GV n) (hxy : x ≠ y)
    (g : GV n → ℝ) (hg : Measurable g) (hp : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ sm106Prob σ x g - phi s ≤
      c * (sm106Prob σ y g - phi (s - ‖x - y‖ / σ)) := by
  let d := ‖x - y‖ / σ
  have hd : 0 < d := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hσ
  let e := (d / 2 - s) * d
  let c := Real.exp e
  have hc : 0 < c := Real.exp_pos _
  have he : e / d = d / 2 - s := mul_div_cancel_right₀ _ hd.ne'
  let Δ := phi s - c * phi (s - d)
  have hh : ∀ S : Set (GV n), MeasurableSet S →
      (gm σ x).real S ≤ c * (gm σ y).real S + Δ := by
    apply (gm_pair σ e Δ hσ x y hxy).mpr
    intro S hS
    have h := scalar_le d e hd S hS
    rwa [he, show d / 2 - (d / 2 - s) = s by ring,
      show -d / 2 - (d / 2 - s) = s - d by ring] at h
  let _ := sm106_gprob σ x
  let _ := sm106_gprob σ y
  have h : sm106Prob σ x g ≤ c * sm106Prob σ y g + (phi s - c * phi (s - d)) :=
    sm106_layer _ _ _ _ hc.le hh g hg (fun z => (hp z).1) (fun z => (hp z).2)
  refine ⟨c, hc, ?_⟩
  change sm106Prob σ x g - phi s ≤ c * (sm106Prob σ y g - phi (s - d))
  linarith only [h]

theorem sm106_move {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (x y : GV n)
    (g : GV n → ℝ) (hg : Measurable g) (hp : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    (phi s ≤ sm106Prob σ x g → phi (s - ‖x - y‖ / σ) ≤ sm106Prob σ y g) ∧
    (sm106Prob σ x g ≤ phi s → sm106Prob σ y g ≤ phi (s + ‖x - y‖ / σ)) := by
  by_cases hxy : x = y
  · subst y
    simp
  constructor
  · obtain ⟨c, hc, hu⟩ := sm106_line σ hσ x y hxy g hg hp s
    intro h
    by_contra! h'
    exact (not_le.mpr (mul_neg_of_pos_of_neg hc (sub_neg.mpr h'))) ((sub_nonneg.mpr h).trans hu)
  · obtain ⟨c, hc, hu⟩ := sm106_line σ hσ y x (Ne.symm hxy) g hg hp (s + ‖x - y‖ / σ)
    rw [norm_sub_rev y x, add_sub_cancel_right] at hu
    intro h
    exact sub_nonpos.mp (hu.trans (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)))

open MeasureTheory ProbabilityTheory

theorem sm106_strict : StrictMono phi := by
  intro x y hxy
  unfold phi
  rw [← Set.Iic_union_Ioc_eq_Iic hxy.le,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  apply lt_add_of_pos_right
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hzero
  have hv : volume (Set.Ioc x y) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
  rw [Real.volume_Ioc] at hv
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hv

theorem sm106_below {a : ℝ} (ha : 0 < a) : ∃ s, phi s ≤ a := by
  obtain ⟨s, hs⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (eventually_lt_nhds ha)).exists
  rw [cdf_eq_real] at hs
  exact ⟨s, hs.le⟩

theorem sm106_above {b : ℝ} (hb : b < 1) : ∃ t, b ≤ phi t := by
  obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (eventually_gt_nhds hb)).exists
  rw [cdf_eq_real] at ht
  exact ⟨t, ht.le⟩

theorem sm106_quantile {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    phi (Function.invFun phi p) = p :=
  Function.invFun_eq (mem_range_of_exists_le_of_exists_ge phi_continuous
    (sm106_below hp) (sm106_above hp'))

theorem sm106_cut_iff (σ a b r : ℝ) (hσ : 0 < σ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    sm106Ball σ a b r ↔ ∃ s t : ℝ, phi s ≤ a ∧ b ≤ phi t ∧ 2 * r < σ * (s - t) := by
  constructor
  · rintro ⟨hba, hin⟩
    have ha0 := hb.1.trans_lt hba
    have hb1 := hba.trans_le ha.2
    obtain ⟨d, hd⟩ := exists_gt (2 * r / σ)
    have hgap := (div_lt_iff₀' hσ).mp hd
    rcases ha.2.eq_or_lt with h | ha1
    · obtain ⟨t, ht⟩ := sm106_above hb1
      refine ⟨d + t, t, ?_, ht, ?_⟩
      · rw [h]
        exact measureReal_le_one
      · rwa [add_sub_cancel_right]
    rcases hb.1.eq_or_lt with h | hb0
    · obtain ⟨s, hs⟩ := sm106_below ha0
      refine ⟨s, s - d, hs, ?_, ?_⟩
      · rw [← h]
        exact measureReal_nonneg
      · rwa [sub_sub_cancel]
    have hrad := (hin.resolve_left ha1.ne).resolve_left hb0.ne'
    exact ⟨_, _, (sm106_quantile ha0 ha1).le, (sm106_quantile hb0 hb1).ge,
      by linarith only [hrad]⟩
  · rintro ⟨s, t, hs, ht, hgap⟩
    have hts : t < s := sub_pos.mp (pos_of_mul_pos_right
      ((mul_nonneg (by norm_num) hr).trans_lt hgap) hσ.le)
    have hba := ht.trans_lt ((sm106_strict hts).trans_le hs)
    refine ⟨hba, ?_⟩
    rcases ha.2.eq_or_lt with h | ha1
    · exact Or.inl h
    right
    rcases hb.1.eq_or_lt with h | hb0
    · exact Or.inl h.symm
    right
    have hsa : s ≤ Function.invFun phi a := sm106_strict.le_iff_le.mp
      (hs.trans (sm106_quantile (hb.1.trans_lt hba) ha1).ge)
    have hbt : Function.invFun phi b ≤ t := sm106_strict.le_iff_le.mp
      ((sm106_quantile hb0 (hba.trans_le ha.2)).le.trans ht)
    have hrad := hgap.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub hsa hbt) hσ.le)
    linarith only [hrad]

theorem sm106_cut (σ a b r : ℝ) (hσ : 0 < σ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hin : sm106Ball σ a b r) :
    ∃ s t : ℝ, phi s ≤ a ∧ b ≤ phi t ∧ 2 * r < σ * (s - t) :=
  (sm106_cut_iff σ a b r hσ ha hb hr).mp hin

theorem prove_claim_1 : claim_1 := by
  intro n Y σ hσ g hm hp x A a b ha hb hA _ hB δ hδ c hc
  obtain ⟨s, t, hs, ht, hgap⟩ :=
    sm106_cut σ a b ‖δ‖ hσ ha hb (norm_nonneg _) hδ
  have h₁ := (sm106_move σ hσ x (x + δ) (g A) (hm A) (hp A) s).1 (hs.trans hA)
  have h₂ := (sm106_move σ hσ x (x + δ) (g c) (hm c) (hp c) t).2 ((hB c hc).trans ht)
  apply lt_of_le_of_lt h₂
  apply lt_of_lt_of_le _ h₁
  apply sm106_strict
  rw [show x - (x + δ) = -δ by abel, norm_neg]
  have hlt : (2 * ‖δ‖) / σ < s - t :=
    (div_lt_iff₀ hσ).mpr (by rwa [mul_comm (s - t)])
  rw [mul_div_assoc] at hlt
  linarith only [hlt]

end Audit.A11433
