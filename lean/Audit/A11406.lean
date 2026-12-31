import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11406

open MeasureTheory ProbabilityTheory

noncomputable def phi (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

abbrev GV (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def restore {n : ℕ} (u : GV n) (p : GV n × ℝ) : GV n :=
  p.1 - ⟪u, p.1⟫ • u + p.2 • u

noncomputable def gm {n : ℕ} (σ : ℝ) (a : GV n) : Measure (GV n) :=
  (stdGaussian (GV n)).map (fun z ↦ a + σ • z)

def gmPrivate {X : Type*} {n : ℕ} (R : X → X → Prop) (f : X → GV n) (σ ε δ : ℝ) : Prop :=
  ∀ x y, R x y → ∀ S : Set (GV n), MeasurableSet S →
    (gm σ (f x)).real S ≤ Real.exp ε * (gm σ (f y)).real S + δ

def gmDistances {X : Type*} {n : ℕ} (R : X → X → Prop) (f : X → GV n) : Set ℝ :=
  insert 0 {d | ∃ x y, R x y ∧ d = ‖f x - f y‖}

-- [REPAIR] IMPLICIT_GUARD 0 < σ records the positive standard deviation in the denominator of eqn:N (L413).
-- [REPAIR] IMPLICIT_GUARD IsLUB (gmDistances R f) Δ records a finite real supremum, which may be unattained (L313, L413).
-- [REPAIR] SAFE_GENERALIZATION insert 0 preserves every nonempty supremum and gives sensitivity zero for empty adjacency (L313).
-- [REPAIR] SAFE_GENERALIZATION if Δ = 0 then True follows directly from equal adjacent outputs in L306 and avoids division by zero in L413.
def claim_1 : Prop :=
  ∀ {X : Type*} (n : ℕ) (R : X → X → Prop) (f : X → GV n)
    (Δ σ ε δ : ℝ), (∀ x y, R x y → R y x) →
    IsLUB (gmDistances R f) Δ → 0 < σ → 0 ≤ ε → δ ∈ Set.Icc (0 : ℝ) 1 →
    (gmPrivate R f σ ε δ ↔
      if Δ = 0 then True else
        phi (Δ / (2 * σ) - ε * σ / Δ) -
          Real.exp ε * phi (-Δ / (2 * σ) - ε * σ / Δ) ≤ δ)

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

theorem upperAtSup {s : Set ℝ} {D : ℝ} (hD : 0 < D) (hs : IsLUB s D) (g : ℝ → ℝ)
    (hg : ContinuousAt g D) (c : ℝ) (h : ∀ x ∈ s, 0 < x → g x ≤ c) : g D ≤ c := by
  by_contra! hgt
  obtain ⟨x, ⟨hx, hxg⟩, hxs⟩ := mem_closure_iff_nhds.mp (hs.mem_closure hs.nonempty) _
    (Filter.inter_mem (Ioi_mem_nhds hD) (hg.preimage_mem_nhds (Ioi_mem_nhds hgt)))
  exact (not_lt_of_ge (h x hxs hx)) hxg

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

noncomputable def profile (d ε : ℝ) : ℝ :=
  phi (d / 2 - ε / d) - Real.exp ε * phi (-d / 2 - ε / d)

theorem profile_le (d D ε : ℝ) (hdD : d ≤ D) (hD : 0 < D) :
    profile d ε ≤ profile D ε := by
  let t := d / 2 - ε / d
  have hle := scalar_le D ε hD (Set.Iic t) measurableSet_Iic
  rw [scalar_shift D t] at hle
  have hstep : phi (t - D) ≤ phi (-d / 2 - ε / d) :=
    phi_mono (by unfold t; linarith only [hdD])
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hstep (Real.exp_pos ε).le) (phi t)) hle

theorem profile_scale (Δ σ ε : ℝ) :
    profile (Δ / σ) ε =
      phi (Δ / (2 * σ) - ε * σ / Δ) -
        Real.exp ε * phi (-Δ / (2 * σ) - ε * σ / Δ) := by
  unfold profile
  rw [div_div_eq_mul_div, show Δ / σ / 2 = Δ / (2 * σ) by ring,
    show -(Δ / σ) / 2 = -Δ / (2 * σ) by ring]

theorem gm_upper {X : Type*} {n : ℕ} (R : X → X → Prop) (f : X → GV n)
    (Δ σ ε δ : ℝ) (hs : IsLUB (gmDistances R f) Δ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hp : gmPrivate R f σ ε δ) : profile (Δ / σ) ε ≤ δ := by
  let t := Δ / σ / 2 - ε / (Δ / σ)
  have hbound : phi t - Real.exp ε * phi (t - Δ / σ) ≤ δ := by
    refine upperAtSup hΔ hs (fun r ↦ phi t - Real.exp ε * phi (t - r / σ)) ?_ δ ?_
    · have hc : Continuous (fun r ↦ t - r / σ) := by fun_prop
      exact (continuous_const.sub (continuous_const.mul (phi_continuous.comp hc))).continuousAt
    · intro r hr hrp
      rcases hr with hr | ⟨x, y, hxy, rfl⟩
      · exact (hrp.ne' hr).elim
      have hne : f x ≠ f y := sub_ne_zero.mp (norm_pos_iff.mp hrp)
      have h := (gm_pair σ ε δ hσ _ _ hne).mp (hp x y hxy) (Set.Iic t) measurableSet_Iic
      rw [scalar_shift (‖f x - f y‖ / σ) t] at h
      exact h
  have hdiff : t - Δ / σ = -(Δ / σ) / 2 - ε / (Δ / σ) := by
    unfold t
    ring
  rw [hdiff] at hbound
  exact hbound

theorem gm_lower {X : Type*} {n : ℕ} (R : X → X → Prop) (f : X → GV n)
    (Δ σ ε δ : ℝ) (hs : IsLUB (gmDistances R f) Δ) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hb : 0 < Δ → profile (Δ / σ) ε ≤ δ) : gmPrivate R f σ ε δ := by
  intro x y hxy
  by_cases he : f x = f y
  · intro S _
    rw [he]
    exact (le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp_iff.mpr hε)).trans
      (le_add_of_nonneg_right hδ)
  have hd : 0 < ‖f x - f y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdΔ : ‖f x - f y‖ ≤ Δ := hs.1 (Or.inr ⟨x, y, hxy, rfl⟩)
  have hΔ := hd.trans_le hdΔ
  apply (gm_pair σ ε δ hσ _ _ he).mpr
  intro s hs'
  exact (scalar_le _ ε (div_pos hd hσ) s hs').trans
    ((profile_le _ _ ε (div_le_div_of_nonneg_right hdΔ hσ.le) (div_pos hΔ hσ)).trans (hb hΔ))

theorem prove_claim_1 : claim_1 := by
  intro X n R f Δ σ ε δ _ hs hσ hε hδ
  have hΔ : 0 ≤ Δ := hs.1 (Or.inl rfl)
  by_cases hz : Δ = 0
  · rw [ite_eq_left hz]
    exact ⟨fun _ ↦ True.intro, fun _ ↦ gm_lower R f Δ σ ε δ hs hσ hε hδ.1
      (fun hp ↦ (hp.ne' hz).elim)⟩
  rw [ite_eq_right hz, ← profile_scale]
  exact ⟨gm_upper R f Δ σ ε δ hs hσ (lt_of_le_of_ne hΔ (Ne.symm hz)),
    fun hb ↦ gm_lower R f Δ σ ε δ hs hσ hε hδ.1 (fun _ ↦ hb)⟩

end Audit.A11406
