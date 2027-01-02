import Mathlib
import Audit.A10234
import Audit.A10234s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s15

private lemma cont_exp_inner {d : ℕ} (t : Audit.A10234.Vec d) :
    Continuous (fun x : Audit.A10234.Vec d =>
      Complex.exp (Complex.I * ((inner ℝ t x : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id)))

private lemma charFun_map {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (hX : Measurable X)
    (t : Audit.A10234.Vec p) :
    Audit.A10234s15.charFun (μ.map X) t = Audit.A10234.fc μ X t := by
  unfold Audit.A10234s15.charFun Audit.A10234.fc Audit.A10234.ph
  rw [MeasureTheory.integral_map hX.aemeasurable (cont_exp_inner t).aestronglyMeasurable]
  congr 1; ext w
  rw [real_inner_comm]

private lemma charJoint_map {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (u : Audit.A10234.Pairs p q) :
    Audit.A10234s15.charJoint (μ.map (fun w => (X w, Y w))) u.1 u.2 =
      Audit.A10234.joint μ X Y u := by
  unfold Audit.A10234s15.charJoint Audit.A10234.joint Audit.A10234.ph
  have hXY : Measurable (fun w => (X w, Y w)) := hX.prodMk hY
  have hcont : Continuous (fun z : Audit.A10234.Pairs p q =>
      Complex.exp (Complex.I * (((inner ℝ u.1 z.1 + inner ℝ u.2 z.2 : ℝ) : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd))))
  rw [MeasureTheory.integral_map hXY.aemeasurable hcont.aestronglyMeasurable]
  congr 1; ext w
  rw [← Complex.exp_add, real_inner_comm u.1 (X w), real_inner_comm u.2 (Y w)]
  push_cast; ring_nf

private lemma charDiff_map {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (u : Audit.A10234.Pairs p q) :
    Audit.A10234s15.characteristicDifference (μ.map (fun w => (X w, Y w))) u =
      Audit.A10234.gap μ X Y u := by
  unfold Audit.A10234s15.characteristicDifference Audit.A10234.gap
    Audit.A10234s15.marginalX Audit.A10234s15.marginalY
  have hXY : Measurable (fun w => (X w, Y w)) := hX.prodMk hY
  rw [MeasureTheory.Measure.map_map measurable_fst hXY,
    MeasureTheory.Measure.map_map measurable_snd hXY,
    charJoint_map μ X Y hX hY u]
  have hfx : Audit.A10234s15.charFun (μ.map (Prod.fst ∘ fun w => (X w, Y w))) u.1 =
      Audit.A10234.fc μ X u.1 := charFun_map μ X hX u.1
  have hfy : Audit.A10234s15.charFun (μ.map (Prod.snd ∘ fun w => (X w, Y w))) u.2 =
      Audit.A10234.fc μ Y u.2 := charFun_map μ Y hY u.2
  rw [hfx, hfy]

private lemma continuous_charDiff {p q : ℕ}
    (ξ : MeasureTheory.Measure (Audit.A10234s15.E p × Audit.A10234s15.E q))
    [MeasureTheory.IsProbabilityMeasure ξ] :
    Continuous (Audit.A10234s15.characteristicDifference ξ) := by
  have hcf : ∀ {d : ℕ} (ν : MeasureTheory.Measure (Audit.A10234s15.E d))
      [MeasureTheory.IsProbabilityMeasure ν],
      Continuous (Audit.A10234s15.charFun ν) := by
    intro d ν _
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro r; exact (cont_exp_inner r).aestronglyMeasurable
    · intro r; filter_upwards with x
      have : ‖Complex.exp (Complex.I * ((inner ℝ r x : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      linarith
    · exact MeasureTheory.integrable_const 1
    · filter_upwards with x
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))
  have hcj : Continuous (fun u : Audit.A10234s15.E p × Audit.A10234s15.E q =>
      Audit.A10234s15.charJoint ξ u.1 u.2) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro u
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd))))).aestronglyMeasurable
    · intro u; filter_upwards with z
      have : ‖Complex.exp (Complex.I * (((inner ℝ u.1 z.1 + inner ℝ u.2 z.2 : ℝ) : ℂ)))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      linarith
    · exact MeasureTheory.integrable_const 1
    · filter_upwards with z
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.inner continuous_const).add (continuous_snd.inner continuous_const))))
  haveI : MeasureTheory.IsProbabilityMeasure (Audit.A10234s15.marginalX ξ) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  haveI : MeasureTheory.IsProbabilityMeasure (Audit.A10234s15.marginalY ξ) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact hcj.sub (((hcf _).comp continuous_fst).mul ((hcf _).comp continuous_snd))

theorem solution : Audit.A10234.claim_15 ↔ Audit.A10234s15.claim_1 := by
  constructor
  · intro h p q hp hq ξ hξ w hw hInt
    haveI : MeasureTheory.IsProbabilityMeasure ξ := ⟨hξ⟩
    set γ := Audit.A10234s15.characteristicDifference ξ
    have hγ_cont : Continuous γ := continuous_charDiff ξ
    have hns_cont : Continuous (fun u => Complex.normSq (γ u)) :=
      Complex.continuous_normSq.comp hγ_cont
    let g : Audit.A10234s15.E p × Audit.A10234s15.E q → ℝ :=
      fun u => w u * Complex.normSq (γ u)
    have hg_aesm : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume :=
      hInt.aestronglyMeasurable
    let g' := hg_aesm.mk g
    have hg'_meas : Measurable g' := hg_aesm.stronglyMeasurable_mk.measurable
    let E := MeasureTheory.toMeasurable MeasureTheory.volume {u | g u ≠ g' u}
    have hE_meas : MeasurableSet E := MeasureTheory.measurableSet_toMeasurable _ _
    have hE_zero : MeasureTheory.volume E = 0 := by
      rw [MeasureTheory.measure_toMeasurable]
      exact hg_aesm.ae_eq_mk
    letI : DecidablePred (fun u => u ∈ E ∨ γ u = 0) := Classical.decPred _
    let w' : Audit.A10234s15.E p × Audit.A10234s15.E q → ℝ :=
      fun u => if u ∈ E ∨ γ u = 0 then 1 else g' u / Complex.normSq (γ u)
    have hw'_meas : Measurable w' := by
      refine Measurable.ite ?_ measurable_const (hg'_meas.div hns_cont.measurable)
      exact hE_meas.union (isClosed_singleton.preimage hγ_cont).measurableSet
    have hw'_pos : ∀ u, 0 < w' u := by
      intro u
      by_cases hcond : u ∈ E ∨ γ u = 0
      · change 0 < if u ∈ E ∨ γ u = 0 then (1 : ℝ) else g' u / Complex.normSq (γ u)
        rw [ite_eq_left hcond]; norm_num
      · push_neg at hcond
        rcases hcond with ⟨huE, hγ0⟩
        have heq : g u = g' u := by
          by_contra hne
          exact huE (MeasureTheory.subset_toMeasurable _ _ hne)
        have hns_pos : 0 < Complex.normSq (γ u) := Complex.normSq_pos.mpr hγ0
        change 0 < if u ∈ E ∨ γ u = 0 then (1 : ℝ) else g' u / Complex.normSq (γ u)
        rw [ite_eq_right (by simp [huE, hγ0]), ← heq]
        exact div_pos (mul_pos (hw u) hns_pos) hns_pos
    have hae : (fun u => ‖Audit.A10234.gap ξ Prod.fst Prod.snd u‖ ^ 2 * w' u) =ᵐ[MeasureTheory.volume] g := by
      have hgap_eq : ∀ u, Audit.A10234.gap ξ Prod.fst Prod.snd u = γ u := by
        intro u
        have := charDiff_map ξ Prod.fst Prod.snd measurable_fst measurable_snd u
        simpa [MeasureTheory.Measure.map_id] using this.symm
      have hnotE : ∀ᵐ u ∂MeasureTheory.volume, u ∉ E := by
        rw [MeasureTheory.ae_iff]
        simpa using hE_zero
      filter_upwards [hnotE] with u huE
      rw [hgap_eq u, ← Complex.normSq_eq_norm_sq]
      by_cases hγ0 : γ u = 0
      · simp [g, hγ0]
      · have heq : g u = g' u := by
          by_contra hne
          exact huE (MeasureTheory.subset_toMeasurable _ _ hne)
        have hns_ne : Complex.normSq (γ u) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hγ0)
        change Complex.normSq (γ u) * (if u ∈ E ∨ γ u = 0 then (1 : ℝ) else g' u / Complex.normSq (γ u)) = g u
        rw [ite_eq_right (by simp [huE, hγ0]), ← heq]
        change Complex.normSq (γ u) * (w u * Complex.normSq (γ u) / Complex.normSq (γ u)) = w u * Complex.normSq (γ u)
        field_simp [hns_ne]
    have hInt' : MeasureTheory.Integrable (fun u => ‖Audit.A10234.gap ξ Prod.fst Prod.snd u‖ ^ 2 * w' u) :=
      hInt.congr hae.symm
    have hres := h p q hp hq (Audit.A10234.Pairs p q) ξ inferInstance Prod.fst Prod.snd
      measurable_fst measurable_snd w' hw'_meas hw'_pos hInt'
    unfold Audit.A10234s15.weightedNormSq
    rw [← MeasureTheory.integral_congr_ae hae, hres]
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [Audit.A10234s15.marginalX, Audit.A10234s15.marginalY]
  · intro h p q hp hq Ω _ μ hμ X Y hX hY w _ hw hInt
    let ξ := μ.map (fun ω => (X ω, Y ω))
    have hXY : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    have hξ : ξ Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hXY MeasurableSet.univ, Set.preimage_univ,
        MeasureTheory.measure_univ]
    have heq : (fun u => w u * Complex.normSq (Audit.A10234s15.characteristicDifference ξ u)) =
        (fun u => ‖Audit.A10234.gap μ X Y u‖ ^ 2 * w u) := by
      ext u
      rw [charDiff_map μ X Y hX hY u, Complex.normSq_eq_norm_sq, mul_comm]
    have hInt' : MeasureTheory.Integrable
        (fun u => w u * Complex.normSq (Audit.A10234s15.characteristicDifference ξ u))
        MeasureTheory.volume := by
      simpa [heq] using hInt
    have hres := h p q hp hq ξ hξ w hw hInt'
    unfold Audit.A10234s15.weightedNormSq at hres
    rw [heq] at hres
    rw [hres, ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    simp [ξ, Audit.A10234s15.marginalX, Audit.A10234s15.marginalY,
      MeasureTheory.Measure.map_map measurable_fst hXY,
      MeasureTheory.Measure.map_map measurable_snd hXY, Function.comp_def]

end Sub.S10234s15
