import Mathlib
import Audit.A4535
import Audit.A4535s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4535s2

private lemma rademacherLaw_eq_fairSign :
    Audit.A4535.rademacherLaw = Audit.A4535s2.fairSign := by
  unfold Audit.A4535.rademacherLaw Audit.A4535s2.fairSign
  rw [smul_add]
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [h12]

private lemma aemeasurable_of_map_eq_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {f : Ω → ℝ}
    (h : MeasureTheory.Measure.map f P = Audit.A4535.rademacherLaw) :
    AEMeasurable f P := by
  by_contra hnot
  have hmap := MeasureTheory.Measure.map_of_not_aemeasurable_of_ne_zero hnot
    (MeasureTheory.IsProbabilityMeasure.ne_zero P)
  rw [h] at hmap
  have h1 : Audit.A4535.rademacherLaw {1} = (1 / 2 : ENNReal) := by
    rw [rademacherLaw_eq_fairSign]
    unfold Audit.A4535s2.fairSign
    simp [MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton (1 : ℝ)),
      show (-1 : ℝ) ≠ 1 by norm_num]
  have hm1 : Audit.A4535.rademacherLaw {(-1 : ℝ)} = (1 / 2 : ENNReal) := by
    rw [rademacherLaw_eq_fairSign]
    unfold Audit.A4535s2.fairSign
    simp [MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton (-1 : ℝ)),
      show (1 : ℝ) ≠ -1 by norm_num]
  have hd1 := congrArg (fun μ => μ {1}) hmap
  have hdm1 := congrArg (fun μ => μ {(-1 : ℝ)}) hmap
  rw [h1, MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton (1 : ℝ))] at hd1
  rw [hm1, MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton (-1 : ℝ))] at hdm1
  by_cases hc : Classical.ofNonempty = (1 : ℝ)
  · simp [hc, show (-1 : ℝ) ≠ 1 by norm_num] at hdm1
  · simp [hc] at hd1

private lemma quadGrad_eq_gradCoord {d : ℕ} (w wstar : Fin d → ℝ) (k : Fin d)
    (x : Fin d → ℝ) (ξ : ℝ) :
    Audit.A4535.quadGrad w wstar x ξ k = Audit.A4535s2.gradCoord w wstar k x ξ := by
  unfold Audit.A4535.quadGrad Audit.A4535s2.gradCoord Audit.A4535.vdot
  simp only [Pi.sub_apply]
  have hsum : (∑ j : Fin d, x j * (w j - wstar j)) =
      (∑ j : Fin d, x j * w j) - (∑ j : Fin d, x j * wstar j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum]
  ring

private lemma vnorm_sq_eq_distSq {d : ℕ} (w wstar : Fin d → ℝ) :
    (Audit.A4535.vnorm (w - wstar)) ^ 2 = Audit.A4535s2.distSq w wstar := by
  unfold Audit.A4535.vnorm Audit.A4535s2.distSq
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  rfl

private lemma ae_abs_le_one_of_fairSign {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {f : Ω → ℝ}
    (hf : ProbabilityTheory.HasLaw f Audit.A4535s2.fairSign P) :
    ∀ᵐ ω ∂P, |f ω| ≤ 1 := by
  have hs : MeasurableSet (({-1, 1} : Set ℝ)ᶜ) := by measurability
  have hmap : P (f ⁻¹' ({-1, 1} : Set ℝ)ᶜ) = 0 := by
    rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hf.aemeasurable hs, hf.map_eq]
    unfold Audit.A4535s2.fairSign
    simp [hs]
  rw [MeasureTheory.ae_iff]
  refine le_antisymm ?_ bot_le
  calc P {ω | ¬ |f ω| ≤ 1}
      ≤ P (f ⁻¹' ({-1, 1} : Set ℝ)ᶜ) := by
        refine MeasureTheory.measure_mono (fun ω hω => ?_)
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        intro hmem
        apply hω
        rcases hmem with h1 | h2
        · rw [h1]; norm_num
        · rw [h2]; norm_num
    _ = 0 := hmap

private lemma ae_sq_eq_one_of_fairSign {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {f : Ω → ℝ}
    (hf : ProbabilityTheory.HasLaw f Audit.A4535s2.fairSign P) :
    ∀ᵐ ω ∂P, f ω * f ω = 1 := by
  have hs : MeasurableSet (({-1, 1} : Set ℝ)ᶜ) := by measurability
  have hmap : P (f ⁻¹' ({-1, 1} : Set ℝ)ᶜ) = 0 := by
    rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hf.aemeasurable hs, hf.map_eq]
    unfold Audit.A4535s2.fairSign
    simp [hs]
  rw [MeasureTheory.ae_iff]
  refine le_antisymm ?_ bot_le
  calc P {ω | ¬ f ω * f ω = 1}
      ≤ P (f ⁻¹' ({-1, 1} : Set ℝ)ᶜ) := by
        refine MeasureTheory.measure_mono (fun ω hω => ?_)
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        intro hmem
        apply hω
        rcases hmem with h1 | h2
        · rw [h1]; norm_num
        · rw [h2]; norm_num
    _ = 0 := hmap

private lemma integrable_exp_mul_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {ξ : Ω → ℝ} {σ : NNReal}
    (hξ : ProbabilityTheory.HasLaw ξ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P)
    (t : ℝ) :
    MeasureTheory.Integrable (fun ω => Real.exp (t * ξ ω)) P := by
  have hint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * x))
      (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal t
  rw [← hξ.map_eq] at hint
  exact (MeasureTheory.integrable_map_measure
    (by fun_prop : Measurable (fun x : ℝ => Real.exp (t * x))).aestronglyMeasurable
    hξ.aemeasurable).mp hint

private lemma integrable_gradCoord {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X : Ω → Fin d → ℝ} {ξ : Ω → ℝ} {σ : NNReal}
    (hX : ∀ j : Fin d, ProbabilityTheory.HasLaw (fun ω => X ω j) Audit.A4535s2.fairSign P)
    (hξ : ProbabilityTheory.HasLaw ξ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P)
    (w w₀ : Fin d → ℝ) (k : Fin d) :
    MeasureTheory.Integrable (fun ω => Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω)) P := by
  have hXm : ∀ j : Fin d, AEMeasurable (fun ω => X ω j) P := fun j => (hX j).aemeasurable
  have hZm : MeasureTheory.AEStronglyMeasurable
      (fun ω => Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω)) P := by
    have hZae : AEMeasurable (fun ω => Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω)) P := by
      unfold Audit.A4535s2.gradCoord
      refine (hXm k).mul (AEMeasurable.sub ?_ ?_)
      · exact Finset.aemeasurable_fun_sum Finset.univ (fun j _ => (hXm j).mul_const _)
      · exact (Finset.aemeasurable_fun_sum Finset.univ (fun j _ => (hXm j).mul_const _)).add
          hξ.aemeasurable
    exact hZae.aestronglyMeasurable
  have hae_X : ∀ᵐ ω ∂P, ∀ j : Fin d, |X ω j| ≤ 1 :=
    MeasureTheory.ae_all_iff.mpr (fun j => ae_abs_le_one_of_fairSign (hX j))
  let C : ℝ := ∑ j : Fin d, |w j - w₀ j|
  let B : Ω → ℝ := fun ω => C + Real.exp (1 * ξ ω) + Real.exp ((-1) * ξ ω)
  have hB : MeasureTheory.Integrable B P :=
    ((MeasureTheory.integrable_const C).add (integrable_exp_mul_of_gaussian hξ 1)).add
      (integrable_exp_mul_of_gaussian hξ (-1))
  refine hB.mono' hZm ?_
  filter_upwards [hae_X] with ω hω
  rw [Real.norm_eq_abs, ← quadGrad_eq_gradCoord]
  unfold Audit.A4535.quadGrad Audit.A4535.vdot
  simp only [Pi.sub_apply]
  rw [abs_mul]
  have hk : |X ω k| ≤ 1 := hω k
  have hdiff : |((∑ j : Fin d, X ω j * (w j - w₀ j)) - ξ ω)| ≤ C + |ξ ω| := by
    refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hω j)
  have hξabs : |ξ ω| ≤ Real.exp (1 * ξ ω) + Real.exp ((-1) * ξ ω) := by
    rcases le_total 0 (ξ ω) with hpos | hneg
    · rw [abs_of_nonneg hpos, one_mul]
      linarith [Real.add_one_le_exp (ξ ω), Real.exp_pos ((-1) * ξ ω)]
    · rw [abs_of_nonpos hneg, show (-1 : ℝ) * ξ ω = -ξ ω by ring]
      linarith [Real.add_one_le_exp (-ξ ω), Real.exp_pos (1 * ξ ω)]
  calc |X ω k| * |(∑ j : Fin d, X ω j * (w j - w₀ j)) - ξ ω|
      ≤ 1 * (C + |ξ ω|) := mul_le_mul hk hdiff (abs_nonneg _) zero_le_one
    _ = C + |ξ ω| := one_mul _
    _ ≤ C + (Real.exp (1 * ξ ω) + Real.exp ((-1) * ξ ω)) := add_le_add le_rfl hξabs
    _ = B ω := by ring

private lemma integrable_exp_gradCoord {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X : Ω → Fin d → ℝ} {ξ : Ω → ℝ} {σ : NNReal}
    (hX : ∀ j : Fin d, ProbabilityTheory.HasLaw (fun ω => X ω j) Audit.A4535s2.fairSign P)
    (hξ : ProbabilityTheory.HasLaw ξ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P)
    (w w₀ : Fin d → ℝ) (k : Fin d) (t μ : ℝ) :
    MeasureTheory.Integrable
      (fun ω => Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ))) P := by
  have hXm : ∀ j : Fin d, AEMeasurable (fun ω => X ω j) P := fun j => (hX j).aemeasurable
  have hMm : MeasureTheory.AEStronglyMeasurable
      (fun ω => Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ))) P := by
    have hMae : AEMeasurable
        (fun ω => Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ))) P := by
      refine AEMeasurable.exp (AEMeasurable.const_mul (AEMeasurable.sub_const ?_ μ) t)
      unfold Audit.A4535s2.gradCoord
      refine (hXm k).mul (AEMeasurable.sub ?_ ?_)
      · exact Finset.aemeasurable_fun_sum Finset.univ (fun j _ => (hXm j).mul_const _)
      · exact (Finset.aemeasurable_fun_sum Finset.univ (fun j _ => (hXm j).mul_const _)).add
          hξ.aemeasurable
    exact hMae.aestronglyMeasurable
  have hae_X : ∀ᵐ ω ∂P, ∀ j : Fin d, |X ω j| ≤ 1 :=
    MeasureTheory.ae_all_iff.mpr (fun j => ae_abs_le_one_of_fairSign (hX j))
  let C : ℝ := Real.exp (|t| * ((∑ j : Fin d, |w j - w₀ j|) + |μ|))
  let B : Ω → ℝ := fun ω => C * (Real.exp (t * ξ ω) + Real.exp ((-t) * ξ ω))
  have hB : MeasureTheory.Integrable B P :=
    ((integrable_exp_mul_of_gaussian hξ t).add (integrable_exp_mul_of_gaussian hξ (-t))).const_mul C
  refine hB.mono' hMm ?_
  filter_upwards [hae_X] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hZ : |Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω)| ≤
      (∑ j : Fin d, |w j - w₀ j|) + |ξ ω| := by
    rw [← quadGrad_eq_gradCoord]
    unfold Audit.A4535.quadGrad Audit.A4535.vdot
    simp only [Pi.sub_apply]
    rw [abs_mul]
    have hdiff : |((∑ j : Fin d, X ω j * (w j - w₀ j)) - ξ ω)| ≤
        (∑ j : Fin d, |w j - w₀ j|) + |ξ ω| := by
      refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hω j)
    calc |X ω k| * |(∑ j : Fin d, X ω j * (w j - w₀ j)) - ξ ω|
        ≤ 1 * ((∑ j : Fin d, |w j - w₀ j|) + |ξ ω|) :=
          mul_le_mul (hω k) hdiff (abs_nonneg _) zero_le_one
      _ = (∑ j : Fin d, |w j - w₀ j|) + |ξ ω| := one_mul _
  have hexp_le : t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ) ≤
      |t| * ((∑ j : Fin d, |w j - w₀ j|) + |μ|) + |t| * |ξ ω| := by
    calc t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ)
        ≤ |t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ)| := le_abs_self _
      _ = |t| * |Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ| := abs_mul _ _
      _ ≤ |t| * (|Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω)| + |μ|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |t| * (((∑ j : Fin d, |w j - w₀ j|) + |ξ ω|) + |μ|) :=
          mul_le_mul_of_nonneg_left (add_le_add hZ le_rfl) (abs_nonneg _)
      _ = |t| * ((∑ j : Fin d, |w j - w₀ j|) + |μ|) + |t| * |ξ ω| := by ring
  have hξexp : Real.exp (|t| * |ξ ω|) ≤ Real.exp (t * ξ ω) + Real.exp ((-t) * ξ ω) := by
    rw [← abs_mul]
    rcases le_total 0 (t * ξ ω) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith [Real.exp_pos ((-t) * ξ ω)]
    · rw [abs_of_nonpos hneg, show -(t * ξ ω) = (-t) * ξ ω by ring]
      linarith [Real.exp_pos (t * ξ ω)]
  calc Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) - μ))
      ≤ Real.exp (|t| * ((∑ j : Fin d, |w j - w₀ j|) + |μ|) + |t| * |ξ ω|) :=
        Real.exp_le_exp.mpr hexp_le
    _ = C * Real.exp (|t| * |ξ ω|) := Real.exp_add _ _
    _ ≤ C * (Real.exp (t * ξ ω) + Real.exp ((-t) * ξ ω)) :=
        mul_le_mul_of_nonneg_left hξexp (Real.exp_pos _).le

private lemma ulift_map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace (ULift Ω)]
    (hup : Measurable (ULift.up : Ω → ULift Ω)) (hdown : Measurable (ULift.down : ULift Ω → Ω))
    {P : MeasureTheory.Measure Ω} {f : Ω → α} (hf : AEMeasurable f P) :
    MeasureTheory.Measure.map (fun ω' : ULift Ω => f ω'.down)
      (MeasureTheory.Measure.map ULift.up P) = MeasureTheory.Measure.map f P := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[P] g := hf.ae_eq_mk
  obtain ⟨t, hsub, ht_meas, ht0⟩ := MeasureTheory.exists_measurable_superset_of_null (MeasureTheory.ae_iff.mp hfg)
  have hae' : (fun ω' : ULift Ω => f ω'.down) =ᵐ[MeasureTheory.Measure.map ULift.up P]
      (fun ω' : ULift Ω => g ω'.down) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine le_antisymm ?_ bot_le
    calc MeasureTheory.Measure.map ULift.up P {ω' | ¬ f ω'.down = g ω'.down}
        ≤ MeasureTheory.Measure.map ULift.up P (ULift.down ⁻¹' t) :=
          MeasureTheory.measure_mono (fun ω' hω' => hsub hω')
      _ = P (ULift.up ⁻¹' (ULift.down ⁻¹' t)) :=
          MeasureTheory.Measure.map_apply hup (ht_meas.preimage hdown)
      _ = 0 := ht0
  rw [MeasureTheory.Measure.map_congr hae']
  change MeasureTheory.Measure.map (g ∘ ULift.down) (MeasureTheory.Measure.map ULift.up P) = _
  rw [MeasureTheory.Measure.map_map (hg.comp hdown) hup]
  exact MeasureTheory.Measure.map_congr hfg.symm

private lemma ulift_aemeasurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace (ULift Ω)]
    (hup : Measurable (ULift.up : Ω → ULift Ω)) (hdown : Measurable (ULift.down : ULift Ω → Ω))
    {P : MeasureTheory.Measure Ω} {f : Ω → α} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω' : ULift Ω => f ω'.down) (MeasureTheory.Measure.map ULift.up P) := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[P] g := hf.ae_eq_mk
  obtain ⟨t, hsub, ht_meas, ht0⟩ := MeasureTheory.exists_measurable_superset_of_null (MeasureTheory.ae_iff.mp hfg)
  have hae' : (fun ω' : ULift Ω => g ω'.down) =ᵐ[MeasureTheory.Measure.map ULift.up P]
      (fun ω' : ULift Ω => f ω'.down) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine le_antisymm ?_ bot_le
    calc MeasureTheory.Measure.map ULift.up P {ω' | ¬ g ω'.down = f ω'.down}
        ≤ MeasureTheory.Measure.map ULift.up P (ULift.down ⁻¹' t) :=
          MeasureTheory.measure_mono (fun ω' hω' => hsub (Ne.symm hω'))
      _ = P (ULift.up ⁻¹' (ULift.down ⁻¹' t)) :=
          MeasureTheory.Measure.map_apply hup (ht_meas.preimage hdown)
      _ = 0 := ht0
  exact (hg.comp hdown).aemeasurable.congr hae'

theorem solution : Audit.A4535.claim_2 ↔ Audit.A4535s2.claim_1 := by
  unfold Audit.A4535.claim_2 Audit.A4535s2.claim_1
  constructor
  · intro h2 d hd W hconv hcomp w₀ hw₀ σ Ω _ P _ X ξ hi hX hξ hInd w hw G k
    dsimp only [G]
    letI : MeasurableSpace (ULift Ω) := MeasurableSpace.comap ULift.down inferInstance
    have hup : Measurable (ULift.up : Ω → ULift Ω) :=
      fun _ ⟨t, ht, hst⟩ => by rw [← hst]; exact ht
    have hdown : Measurable (ULift.down : ULift Ω → Ω) := comap_measurable ULift.down
    let P' : MeasureTheory.Measure (ULift Ω) := MeasureTheory.Measure.map ULift.up P
    haveI : MeasureTheory.IsProbabilityMeasure P' :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hup.aemeasurable).mpr inferInstance
    let X' : ULift Ω → Fin d → ℝ := fun ω' => X ω'.down
    let ξ' : ULift Ω → ℝ := fun ω' => ξ ω'.down
    have hX_meas : AEMeasurable X P := AEMeasurable.of_eval (fun j => (hX j).aemeasurable)
    have hX'_meas : AEMeasurable X' P' :=
      AEMeasurable.of_eval (fun j => ulift_aemeasurable hup hdown (hX j).aemeasurable)
    have hξ'_meas : AEMeasurable ξ' P' := ulift_aemeasurable hup hdown hξ.aemeasurable
    have hReg' : Audit.A4535.RegressionRademacher P' X' ξ' (σ : ℝ) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        rw [ulift_map_eq hup hdown (hX j).aemeasurable, rademacherLaw_eq_fairSign]
        exact (hX j).map_eq
      · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro s sets hsets
        let T : Set (Fin d → ℝ) := ⋂ j ∈ s, (fun y : Fin d → ℝ => y j) ⁻¹' sets j
        have hT : MeasurableSet T :=
          MeasurableSet.biInter s.countable_toSet (fun j hj => (hsets j hj).preimage (measurable_pi_apply j))
        have hpre' : (⋂ j ∈ s, (fun ω' => X' ω' j) ⁻¹' sets j) = X' ⁻¹' T := by
          ext ω'; simp [T]
        have hpre : (⋂ j ∈ s, (fun ω => X ω j) ⁻¹' sets j) = X ⁻¹' T := by
          ext ω; simp [T]
        rw [hpre', ← MeasureTheory.Measure.map_apply_of_aemeasurable hX'_meas hT,
          ulift_map_eq hup hdown hX_meas, MeasureTheory.Measure.map_apply_of_aemeasurable hX_meas hT, ← hpre]
        rw [ProbabilityTheory.iIndepFun.measure_inter_preimage_eq_mul hi s hsets]
        refine Finset.prod_congr rfl (fun j hj => ?_)
        rw [← MeasureTheory.Measure.map_apply_of_aemeasurable (ulift_aemeasurable hup hdown (hX j).aemeasurable) (hsets j hj),
          ulift_map_eq hup hdown (hX j).aemeasurable,
          MeasureTheory.Measure.map_apply_of_aemeasurable (hX j).aemeasurable (hsets j hj)]
      · rw [ulift_map_eq hup hdown hξ.aemeasurable, hξ.map_eq,
          show (σ ^ 2 : NNReal) = ⟨(σ : ℝ) ^ 2, sq_nonneg _⟩ from NNReal.eq (NNReal.coe_pow σ 2)]
      · rw [ProbabilityTheory.IndepFun_iff]
        intro t1 t2 ⟨s, hs, ht1⟩ ⟨t, ht, ht2⟩
        subst ht1 ht2
        have hpair' : AEMeasurable (fun ω' => (ξ' ω', X' ω')) P' := hξ'_meas.prodMk hX'_meas
        have hpair : AEMeasurable (fun ω => (ξ ω, X ω)) P := hξ.aemeasurable.prodMk hX_meas
        have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
        have hpre' : ξ' ⁻¹' s ∩ X' ⁻¹' t = (fun ω' => (ξ' ω', X' ω')) ⁻¹' (s ×ˢ t) := rfl
        have hpre : ξ ⁻¹' s ∩ X ⁻¹' t = (fun ω => (ξ ω, X ω)) ⁻¹' (s ×ˢ t) := rfl
        rw [hpre', ← MeasureTheory.Measure.map_apply_of_aemeasurable hpair' hst,
          ulift_map_eq hup hdown hpair, MeasureTheory.Measure.map_apply_of_aemeasurable hpair hst, ← hpre]
        rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hξ'_meas hs, ulift_map_eq hup hdown hξ.aemeasurable,
          MeasureTheory.Measure.map_apply_of_aemeasurable hξ.aemeasurable hs]
        rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hX'_meas ht, ulift_map_eq hup hdown hX_meas,
          MeasureTheory.Measure.map_apply_of_aemeasurable hX_meas ht]
        exact ProbabilityTheory.IndepFun.meas_inter hInd ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    have hsub := h2 d (ULift Ω) P' X' ξ' (σ : ℝ) W w w₀ k hw₀ hReg'
    unfold Audit.A4535.IsSubExp Audit.A4535.expVal at hsub
    have hZint := integrable_gradCoord hX hξ w w₀ k
    have hZ_ae : AEMeasurable (fun ω => Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω)) P :=
      hZint.aestronglyMeasurable.aemeasurable
    have hZ'_aesm : MeasureTheory.AEStronglyMeasurable
        (fun ω' => Audit.A4535s2.gradCoord w w₀ k (X' ω') (ξ' ω')) P' :=
      (ulift_aemeasurable hup hdown hZ_ae).aestronglyMeasurable
    have hint_eq : (∫ ω', Audit.A4535.quadGrad w w₀ (X' ω') (ξ' ω') k ∂P') =
        ∫ ω, Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) ∂P := by
      have h1 : (fun ω' => Audit.A4535.quadGrad w w₀ (X' ω') (ξ' ω') k) =
          (fun ω' => Audit.A4535s2.gradCoord w w₀ k (X' ω') (ξ' ω')) := by
        ext ω'; exact quadGrad_eq_gradCoord w w₀ k (X' ω') (ξ' ω')
      rw [h1]
      exact MeasureTheory.integral_map hup.aemeasurable hZ'_aesm
    refine ⟨hZint, fun t ht => ?_⟩
    refine ⟨integrable_exp_gradCoord hX hξ w w₀ k t _, ?_⟩
    let v : ℝ := Real.sqrt ((σ : ℝ) ^ 2 + Audit.A4535s2.distSq w w₀)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg ((σ : ℝ) ^ 2 + Audit.A4535s2.distSq w w₀)) with hv0 | hvpos
    · have hvz : v = 0 := hv0.symm
      have hsum0 : (σ : ℝ) ^ 2 + Audit.A4535s2.distSq w w₀ = 0 := by
        have hsq := congrArg (fun r => r ^ 2) hvz
        simp only [v, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
        unfold Audit.A4535s2.distSq at hsq ⊢
        rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))] at hsq
      have hσ0 : (σ : ℝ) = 0 := by
        have h1 : (σ : ℝ) ^ 2 ≤ 0 := by
          unfold Audit.A4535s2.distSq at hsum0
          linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j - w₀ j))]
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
      have hσnn0 : σ = 0 := NNReal.coe_eq_zero.mp hσ0
      have hw_eq : w = w₀ := by
        ext j
        have hdn : 0 ≤ Audit.A4535s2.distSq w w₀ :=
          Finset.sum_nonneg (fun i _ => sq_nonneg (w i - w₀ i))
        have hd0 : Audit.A4535s2.distSq w w₀ = 0 := by linarith [sq_nonneg (σ : ℝ)]
        have hj0 : (w j - w₀ j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i - w₀ i))).mp hd0 j (Finset.mem_univ j)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
      have hξ0 : ∀ᵐ ω ∂P, ξ ω = 0 := by
        have hmap0 : P (ξ ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := by
          have hs : MeasurableSet (({0} : Set ℝ)ᶜ) := (measurableSet_singleton (0 : ℝ)).compl
          rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hξ.aemeasurable hs, hξ.map_eq, hσnn0]
          rw [zero_pow (by norm_num), ProbabilityTheory.gaussianReal_zero_var]
          rw [MeasureTheory.Measure.dirac_apply' _ hs]
          simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
            ↓reduceIte]
        rw [MeasureTheory.ae_iff]
        exact hmap0
      have hZ0 : ∀ᵐ ω ∂P, Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) = 0 := by
        filter_upwards [hξ0] with ω hω
        rw [← quadGrad_eq_gradCoord, hw_eq]
        simp [Audit.A4535.quadGrad, Audit.A4535.vdot, hω]
      have hint0 : (∫ u, Audit.A4535s2.gradCoord w w₀ k (X u) (ξ u) ∂P) = 0 := by
        rw [MeasureTheory.integral_congr_ae hZ0]
        simp
      have hM1 : ∀ᵐ ω ∂P, Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) -
          ∫ u, Audit.A4535s2.gradCoord w w₀ k (X u) (ξ u) ∂P)) = 1 := by
        filter_upwards [hZ0] with ω hω
        rw [hω, hint0]
        simp
      rw [MeasureTheory.integral_congr_ae hM1, MeasureTheory.integral_const,
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
      exact Real.one_le_exp (by positivity)
    · have hveq : Real.sqrt ((σ : ℝ) ^ 2 + (Audit.A4535.vnorm (w - w₀)) ^ 2) = v := by
        rw [vnorm_sq_eq_distSq]
      have ht' : |t| < 1 / Real.sqrt ((σ : ℝ) ^ 2 + (Audit.A4535.vnorm (w - w₀)) ^ 2) := by
        rw [hveq]
        exact (lt_div_iff₀ hvpos).mpr ht
      have hle := hsub.2 t ht'
      have hM'_aesm : MeasureTheory.AEStronglyMeasurable
          (fun ω' => Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X' ω') (ξ' ω') -
            ∫ u, Audit.A4535s2.gradCoord w w₀ k (X u) (ξ u) ∂P))) P' :=
        (ulift_aemeasurable hup hdown (integrable_exp_gradCoord hX hξ w w₀ k t _).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have hintM_eq : (∫ ω', Real.exp (t * (Audit.A4535.quadGrad w w₀ (X' ω') (ξ' ω') k -
            ∫ u, Audit.A4535.quadGrad w w₀ (X' u) (ξ' u) k ∂P')) ∂P') =
          ∫ ω, Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X ω) (ξ ω) -
            ∫ u, Audit.A4535s2.gradCoord w w₀ k (X u) (ξ u) ∂P)) ∂P := by
        rw [hint_eq]
        have h1 : (fun ω' => Real.exp (t * (Audit.A4535.quadGrad w w₀ (X' ω') (ξ' ω') k -
              ∫ u, Audit.A4535s2.gradCoord w w₀ k (X u) (ξ u) ∂P))) =
            (fun ω' => Real.exp (t * (Audit.A4535s2.gradCoord w w₀ k (X' ω') (ξ' ω') -
              ∫ u, Audit.A4535s2.gradCoord w w₀ k (X u) (ξ u) ∂P))) := by
          ext ω'; rw [quadGrad_eq_gradCoord]
        rw [h1]
        exact MeasureTheory.integral_map hup.aemeasurable hM'_aesm
      rw [← hintM_eq]
      refine hle.trans_eq ?_
      rw [hveq]
      dsimp only [v]
      ring
  · intro h1 d Ω _ P _ x ξ σ W w wstar k hwstar hReg
    have hd : 0 < d := Fin.pos k
    have hx_meas : ∀ j : Fin d, AEMeasurable (fun ω => x ω j) P :=
      fun j => aemeasurable_of_map_eq_rademacher (hReg.1 j)
    have hX_meas : AEMeasurable x P := AEMeasurable.of_eval hx_meas
    by_cases hξ_meas : AEMeasurable ξ P
    · let φ : Ω → Audit.A4535s2.Param d × ℝ := fun ω => (x ω, ξ ω)
      have hφ_meas : AEMeasurable φ P := hX_meas.prodMk hξ_meas
      let P₀ : MeasureTheory.Measure (Audit.A4535s2.Param d × ℝ) := MeasureTheory.Measure.map φ P
      haveI : MeasureTheory.IsProbabilityMeasure P₀ :=
        (MeasureTheory.Measure.isProbabilityMeasure_map_iff hφ_meas).mpr inferInstance
      let X₀ : (Audit.A4535s2.Param d × ℝ) → Audit.A4535s2.Param d := Prod.fst
      let ξ₀ : (Audit.A4535s2.Param d × ℝ) → ℝ := Prod.snd
      have hi₀ : ProbabilityTheory.iIndepFun (fun j p => X₀ p j) P₀ := by
        rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro s sets hsets
        have hmeas_j : ∀ j : Fin d, Measurable (fun p : Audit.A4535s2.Param d × ℝ => X₀ p j) :=
          fun j => (measurable_pi_apply j).comp measurable_fst
        have hmeas_inter : MeasurableSet (⋂ j ∈ s, (fun p => X₀ p j) ⁻¹' sets j) :=
          MeasurableSet.biInter s.countable_toSet (fun j hj => (hsets j hj).preimage (hmeas_j j))
        rw [MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas hmeas_inter]
        have hpre : φ ⁻¹' (⋂ j ∈ s, (fun p => X₀ p j) ⁻¹' sets j) =
            ⋂ j ∈ s, (fun ω => x ω j) ⁻¹' sets j := by
          ext ω
          simp [φ, X₀]
        rw [hpre]
        rw [ProbabilityTheory.iIndepFun.measure_inter_preimage_eq_mul hReg.2.1 s hsets]
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hmeas_jset : MeasurableSet ((fun p => X₀ p j) ⁻¹' sets j) :=
          (hsets j hj).preimage (hmeas_j j)
        rw [MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas hmeas_jset]
        rfl
      have hX₀ : ∀ j : Fin d, ProbabilityTheory.HasLaw (fun p => X₀ p j) Audit.A4535s2.fairSign P₀ := by
        intro j
        refine ⟨((measurable_pi_apply j).comp measurable_fst).aemeasurable, ?_⟩
        refine MeasureTheory.Measure.ext (fun s hs => ?_)
        change (MeasureTheory.Measure.map ((fun f : Audit.A4535s2.Param d => f j) ∘ Prod.fst) P₀) s = _
        rw [MeasureTheory.Measure.map_apply ((measurable_pi_apply j).comp measurable_fst) hs,
          MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas
            (hs.preimage ((measurable_pi_apply j).comp measurable_fst)),
          ← rademacherLaw_eq_fairSign, ← hReg.1 j,
          MeasureTheory.Measure.map_apply_of_aemeasurable (hx_meas j) hs]
        rfl
      let σ' : NNReal := ⟨|σ|, abs_nonneg σ⟩
      have hσ' : σ' ^ 2 = ⟨σ ^ 2, sq_nonneg σ⟩ := by
        ext
        change |σ| ^ 2 = σ ^ 2
        rw [sq_abs]
      have hξ₀ : ProbabilityTheory.HasLaw ξ₀ (ProbabilityTheory.gaussianReal 0 (σ' ^ 2)) P₀ := by
        refine ⟨measurable_snd.aemeasurable, ?_⟩
        refine MeasureTheory.Measure.ext (fun s hs => ?_)
        rw [MeasureTheory.Measure.map_apply measurable_snd hs,
          MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas (hs.preimage measurable_snd),
          hσ', ← hReg.2.2.1, MeasureTheory.Measure.map_apply_of_aemeasurable hξ_meas hs]
        rfl
      have hInd₀ : ProbabilityTheory.IndepFun ξ₀ X₀ P₀ := by
        rw [ProbabilityTheory.IndepFun_iff]
        intro t1 t2 ⟨s, hs, ht1⟩ ⟨t, ht, ht2⟩
        subst ht1 ht2
        have hms : MeasurableSet (ξ₀ ⁻¹' s) := hs.preimage measurable_snd
        have hmt : MeasurableSet (X₀ ⁻¹' t) := ht.preimage measurable_fst
        rw [MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas (hms.inter hmt),
          MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas hms,
          MeasureTheory.Measure.map_apply_of_aemeasurable hφ_meas hmt]
        exact ProbabilityTheory.IndepFun.meas_inter hReg.2.2.2 ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      have hcomp_seg : IsCompact (segment ℝ wstar w) := by
        rw [segment_eq_image']
        exact isCompact_Icc.image (by fun_prop)
      have hsub₀ := h1 d hd (segment ℝ wstar w) (convex_segment wstar w) hcomp_seg
        wstar (left_mem_segment ℝ wstar w) σ' (Audit.A4535s2.Param d × ℝ) P₀ X₀ ξ₀ hi₀ hX₀ hξ₀ hInd₀
        w (right_mem_segment ℝ wstar w) k
      have hZ₀_meas : Measurable (fun p : Audit.A4535s2.Param d × ℝ =>
          Audit.A4535s2.gradCoord w wstar k (X₀ p) (ξ₀ p)) := by
        unfold Audit.A4535s2.gradCoord
        refine ((measurable_pi_apply k).comp measurable_fst).mul (Measurable.sub ?_ ?_)
        · exact Finset.measurable_fun_sum Finset.univ
            (fun j _ => ((measurable_pi_apply j).comp measurable_fst).mul_const _)
        · exact (Finset.measurable_fun_sum Finset.univ
            (fun j _ => ((measurable_pi_apply j).comp measurable_fst).mul_const _)).add measurable_snd
      have hint_eq : (∫ p, Audit.A4535s2.gradCoord w wstar k (X₀ p) (ξ₀ p) ∂P₀) =
          Audit.A4535.expVal P (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k) := by
        unfold Audit.A4535.expVal
        change (∫ p, Audit.A4535s2.gradCoord w wstar k (X₀ p) (ξ₀ p) ∂(MeasureTheory.Measure.map φ P)) = _
        rw [MeasureTheory.integral_map hφ_meas hZ₀_meas.aestronglyMeasurable]
        congr 1
        ext ω
        exact (quadGrad_eq_gradCoord w wstar k (x ω) (ξ ω)).symm
      refine ⟨rfl, fun t ht => ?_⟩
      have hvpos : 0 < Real.sqrt (σ ^ 2 + (Audit.A4535.vnorm (w - wstar)) ^ 2) := by
        by_contra hle
        have hv0 : Real.sqrt (σ ^ 2 + (Audit.A4535.vnorm (w - wstar)) ^ 2) = 0 :=
          le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
        rw [hv0, div_zero] at ht
        exact absurd ht (not_lt_of_ge (abs_nonneg t))
      have ht' : |t| * Real.sqrt ((σ' : ℝ) ^ 2 + Audit.A4535s2.distSq w wstar) < 1 := by
        have hveq : Real.sqrt ((σ' : ℝ) ^ 2 + Audit.A4535s2.distSq w wstar) =
            Real.sqrt (σ ^ 2 + (Audit.A4535.vnorm (w - wstar)) ^ 2) := by
          rw [vnorm_sq_eq_distSq, show (σ' : ℝ) ^ 2 = σ ^ 2 from sq_abs σ]
        rw [hveq]
        exact (lt_div_iff₀ hvpos).mp ht
      have hbound := (hsub₀.2 t ht').2
      have hM_meas : Measurable (fun p : Audit.A4535s2.Param d × ℝ =>
          Real.exp (t * (Audit.A4535s2.gradCoord w wstar k (X₀ p) (ξ₀ p) -
            ∫ u, Audit.A4535s2.gradCoord w wstar k (X₀ u) (ξ₀ u) ∂P₀))) :=
        ((hZ₀_meas.sub_const _).const_mul t).exp
      have hintM_eq : (∫ p, Real.exp (t * (Audit.A4535s2.gradCoord w wstar k (X₀ p) (ξ₀ p) -
            ∫ u, Audit.A4535s2.gradCoord w wstar k (X₀ u) (ξ₀ u) ∂P₀)) ∂P₀) =
          ∫ ω, Real.exp (t * (Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k -
            Audit.A4535.expVal P (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k))) ∂P := by
        change (∫ p, Real.exp (t * (Audit.A4535s2.gradCoord w wstar k (X₀ p) (ξ₀ p) -
            ∫ u, Audit.A4535s2.gradCoord w wstar k (X₀ u) (ξ₀ u) ∂P₀))
            ∂(MeasureTheory.Measure.map φ P)) = _
        rw [MeasureTheory.integral_map hφ_meas hM_meas.aestronglyMeasurable, hint_eq]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
        dsimp only
        rw [quadGrad_eq_gradCoord]
      rw [← hintM_eq]
      refine hbound.trans_eq ?_
      congr 1
      have hveq : Real.sqrt ((σ' : ℝ) ^ 2 + Audit.A4535s2.distSq w wstar) =
          Real.sqrt (σ ^ 2 + (Audit.A4535.vnorm (w - wstar)) ^ 2) := by
        have hsq : (σ' : ℝ) ^ 2 = σ ^ 2 := sq_abs σ
        rw [vnorm_sq_eq_distSq, hsq]
      rw [hveq]
      ring
    · refine ⟨rfl, fun t _ => ?_⟩
      by_cases ht0 : t = 0
      · subst ht0
        simp
      · have hnotint : ¬ MeasureTheory.Integrable
            (fun ω => Real.exp (t * (Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k -
              Audit.A4535.expVal P (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k)))) P := by
          intro hint
          have hMae : AEMeasurable
              (fun ω => Real.exp (t * (Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k -
                Audit.A4535.expVal P (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k)))) P :=
            hint.aestronglyMeasurable.aemeasurable
          have hlog : AEMeasurable
              (fun ω => t * (Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k -
                Audit.A4535.expVal P (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k))) P :=
            (Real.measurable_log.comp_aemeasurable hMae).congr
              (Filter.Eventually.of_forall (fun ω => by simp [Real.log_exp]))
          have hZae : AEMeasurable (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k) P :=
            ((hlog.const_mul t⁻¹).add_const
              (Audit.A4535.expVal P (fun ω => Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k))).congr
              (Filter.Eventually.of_forall (fun ω => by dsimp only; rw [inv_mul_cancel_left₀ ht0, sub_add_cancel]))
          have hxk_law : ProbabilityTheory.HasLaw (fun ω => x ω k) Audit.A4535s2.fairSign P :=
            ⟨hx_meas k, (hReg.1 k).trans rademacherLaw_eq_fairSign⟩
          have hsq : ∀ᵐ ω ∂P, x ω k * x ω k = 1 := ae_sq_eq_one_of_fairSign hxk_law
          have hξ_eq : (fun ω => Audit.A4535.vdot (x ω) (w - wstar) -
              x ω k * Audit.A4535.quadGrad w wstar (x ω) (ξ ω) k) =ᵐ[P] ξ := by
            filter_upwards [hsq] with ω hω
            unfold Audit.A4535.quadGrad
            calc Audit.A4535.vdot (x ω) (w - wstar) -
                  x ω k * (x ω k * (Audit.A4535.vdot (x ω) (w - wstar) - ξ ω))
                = Audit.A4535.vdot (x ω) (w - wstar) -
                  (x ω k * x ω k) * (Audit.A4535.vdot (x ω) (w - wstar) - ξ ω) := by ring
              _ = ξ ω := by rw [hω]; ring
          have hvdot_ae : AEMeasurable (fun ω => Audit.A4535.vdot (x ω) (w - wstar)) P := by
            unfold Audit.A4535.vdot
            exact Finset.aemeasurable_fun_sum Finset.univ (fun j _ => (hx_meas j).mul_const _)
          exact hξ_meas ((hvdot_ae.sub ((hx_meas k).mul hZae)).congr hξ_eq)
        rw [MeasureTheory.integral_undef hnotint]
        exact (Real.exp_pos _).le

end Sub.S4535s2
