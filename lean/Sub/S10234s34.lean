import Mathlib
import Audit.A10234
import Audit.A10234s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s34

private lemma cd_eq_c_d (d : ℕ) : Audit.A10234.cd d = Audit.A10234s34.c_d d := rfl

private lemma rpow_add_one {x : ℝ} (d : ℕ) : x ^ ((d : ℝ) + 1) = x ^ (d + 1) := by
  rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma memLp_two_iff_int_sq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {X : Ω → Audit.A10234.Vec d} (hX : Measurable X) :
    MeasureTheory.MemLp X 2 μ ↔ MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable]

private lemma int_prod_of_sq {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {X : Ω → Audit.A10234.Vec p} {Y : Ω → Audit.A10234.Vec q}
    (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (hY2 : MeasureTheory.Integrable (fun ω => ‖Y ω‖ ^ 2) μ) :
    MeasureTheory.Integrable (fun ω => ‖X ω‖ * ‖Y ω‖) μ := by
  have hsum : MeasureTheory.Integrable (fun ω => (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) / 2) μ :=
    (hX2.add hY2).div_const 2
  refine hsum.mono' (hX.norm.mul hY.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]

private lemma int_L_of_sq {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Audit.A10234.Vec p} {Y : Ω → Audit.A10234.Vec q}
    (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (hY2 : MeasureTheory.Integrable (fun ω => ‖Y ω‖ ^ 2) μ) :
    MeasureTheory.Integrable (fun z : Ω × Ω => dist (X z.1) (X z.2) * dist (Y z.1) (Y z.2))
      (μ.prod μ) := by
  have hXY := int_prod_of_sq μ hX hY hX2 hY2
  have hX1 : MeasureTheory.Integrable (fun ω => ‖X ω‖) μ :=
    ((MeasureTheory.memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hX2).integrable one_le_two |>.norm
  have hY1 : MeasureTheory.Integrable (fun ω => ‖Y ω‖) μ :=
    ((MeasureTheory.memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hY2).integrable one_le_two |>.norm
  have hbound : MeasureTheory.Integrable
      (fun z : Ω × Ω => ‖X z.1‖ * ‖Y z.1‖ + ‖X z.1‖ * ‖Y z.2‖ +
        ‖X z.2‖ * ‖Y z.1‖ + ‖X z.2‖ * ‖Y z.2‖) (μ.prod μ) :=
    (((hXY.comp_fst μ).add (hX1.mul_prod hY1)).add (hY1.mul_prod hX1 |>.congr (Filter.Eventually.of_forall fun z => by ring))).add (hXY.comp_snd μ)
  have hm : Measurable (fun z : Ω × Ω => dist (X z.1) (X z.2) * dist (Y z.1) (Y z.2)) :=
    ((hX.comp measurable_fst).dist (hX.comp measurable_snd)).mul
      ((hY.comp measurable_fst).dist (hY.comp measurable_snd))
  refine hbound.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg dist_nonneg dist_nonneg)]
  have hx : dist (X z.1) (X z.2) ≤ ‖X z.1‖ + ‖X z.2‖ := by
    rw [dist_eq_norm]; exact norm_sub_le _ _
  have hy : dist (Y z.1) (Y z.2) ≤ ‖Y z.1‖ + ‖Y z.2‖ := by
    rw [dist_eq_norm]; exact norm_sub_le _ _
  nlinarith [norm_nonneg (X z.1), norm_nonneg (X z.2), norm_nonneg (Y z.1), norm_nonneg (Y z.2), dist_nonneg (x := X z.1) (y := X z.2), dist_nonneg (x := Y z.1) (y := Y z.2)]

private lemma int_M_of_sq {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Audit.A10234.Vec p} {Y : Ω → Audit.A10234.Vec q}
    (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (hY2 : MeasureTheory.Integrable (fun ω => ‖Y ω‖ ^ 2) μ) :
    MeasureTheory.Integrable (fun z : Ω × Ω × Ω => dist (X z.1) (X z.2.1) * dist (Y z.1) (Y z.2.2))
      (μ.prod (μ.prod μ)) := by
  have hXY := int_prod_of_sq μ hX hY hX2 hY2
  have hX1 : MeasureTheory.Integrable (fun ω => ‖X ω‖) μ :=
    ((MeasureTheory.memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hX2).integrable one_le_two |>.norm
  have hY1 : MeasureTheory.Integrable (fun ω => ‖Y ω‖) μ :=
    ((MeasureTheory.memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hY2).integrable one_le_two |>.norm
  have h1 : MeasureTheory.Integrable (fun z : Ω × Ω × Ω => ‖X z.1‖ * ‖Y z.1‖) (μ.prod (μ.prod μ)) :=
    hXY.comp_fst (μ.prod μ)
  have h2 : MeasureTheory.Integrable (fun z : Ω × Ω × Ω => ‖X z.1‖ * ‖Y z.2.2‖) (μ.prod (μ.prod μ)) :=
    hX1.mul_prod (hY1.comp_snd μ)
  have h3 : MeasureTheory.Integrable (fun z : Ω × Ω × Ω => ‖X z.2.1‖ * ‖Y z.1‖) (μ.prod (μ.prod μ)) :=
    (hY1.mul_prod (hX1.comp_fst μ)).congr (Filter.Eventually.of_forall fun z => by ring)
  have h4 : MeasureTheory.Integrable (fun z : Ω × Ω × Ω => ‖X z.2.1‖ * ‖Y z.2.2‖) (μ.prod (μ.prod μ)) :=
    (hX1.mul_prod hY1).comp_snd μ
  have hbound := ((h1.add h2).add h3).add h4
  have hm : Measurable (fun z : Ω × Ω × Ω => dist (X z.1) (X z.2.1) * dist (Y z.1) (Y z.2.2)) :=
    ((hX.comp measurable_fst).dist (hX.comp (measurable_fst.comp measurable_snd))).mul
      ((hY.comp measurable_fst).dist (hY.comp (measurable_snd.comp measurable_snd)))
  refine hbound.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg dist_nonneg dist_nonneg)]
  have hx : dist (X z.1) (X z.2.1) ≤ ‖X z.1‖ + ‖X z.2.1‖ := by
    rw [dist_eq_norm]; exact norm_sub_le _ _
  have hy : dist (Y z.1) (Y z.2.2) ≤ ‖Y z.1‖ + ‖Y z.2.2‖ := by
    rw [dist_eq_norm]; exact norm_sub_le _ _
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (X z.1), norm_nonneg (X z.2.1), norm_nonneg (Y z.1), norm_nonneg (Y z.2.2), dist_nonneg (x := X z.1) (y := X z.2.1), dist_nonneg (x := Y z.1) (y := Y z.2.2)]

private lemma popV2_eq_dCovSq {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) :
    Audit.A10234.popV2 μ X Y =
      Audit.A10234s34.dCovSq p q (μ.map (fun w => (X w, Y w))) := by
  have hXY : Measurable (fun w => (X w, Y w)) := hX.prodMk hY
  unfold Audit.A10234.popV2 Audit.A10234s34.dCovSq
  have hvol :
      (MeasureTheory.volume : MeasureTheory.Measure (Audit.A10234.Pairs p q)) =
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p))).prod
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin q))) := rfl
  rw [hvol]
  congr 1; ext z
  unfold Audit.A10234.powerD Audit.A10234.gap Audit.A10234.joint Audit.A10234.fc
    Audit.A10234.ph Audit.A10234.invK Audit.A10234.cd
    Audit.A10234s34.charJoint Audit.A10234s34.charX Audit.A10234s34.charY Audit.A10234s34.c_d
  have hcj : (∫ w, Complex.exp (Complex.I * (((inner ℝ z.1 w.1 + inner ℝ z.2 w.2 : ℝ) : ℂ)))
      ∂μ.map (fun w => (X w, Y w))) =
      ∫ w, Complex.exp (Complex.I * (inner ℝ (X w) z.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ (Y w) z.2 : ℂ)) ∂μ := by
    have hc : Continuous (fun w : Audit.A10234.Pairs p q =>
        Complex.exp (Complex.I * (((inner ℝ z.1 w.1 + inner ℝ z.2 w.2 : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd))))
    rw [MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    congr 1; ext w
    rw [← Complex.exp_add, real_inner_comm z.1 (X w), real_inner_comm z.2 (Y w)]
    push_cast; ring_nf
  have hcx : (∫ w, Complex.exp (Complex.I * ((inner ℝ z.1 w.1 : ℝ) : ℂ))
      ∂μ.map (fun w => (X w, Y w))) =
      ∫ w, Complex.exp (Complex.I * (inner ℝ (X w) z.1 : ℂ)) ∂μ := by
    have hc : Continuous (fun w : Audit.A10234.Pairs p q =>
        Complex.exp (Complex.I * ((inner ℝ z.1 w.1 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_fst)))
    rw [MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    congr 1; ext w; rw [real_inner_comm z.1 (X w)]
  have hcy : (∫ w, Complex.exp (Complex.I * ((inner ℝ z.2 w.2 : ℝ) : ℂ))
      ∂μ.map (fun w => (X w, Y w))) =
      ∫ w, Complex.exp (Complex.I * (inner ℝ (Y w) z.2 : ℂ)) ∂μ := by
    have hc : Continuous (fun w : Audit.A10234.Pairs p q =>
        Complex.exp (Complex.I * ((inner ℝ z.2 w.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_snd)))
    rw [MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    congr 1; ext w; rw [real_inner_comm z.2 (Y w)]
  rw [hcj, hcx, hcy]
  rw [show (1 : ℝ) + (p : ℝ) = (p : ℝ) + 1 by ring,
    show (1 : ℝ) + (q : ℝ) = (q : ℝ) + 1 by ring]
  ring

private lemma exp_terms_map {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) :
    let ν := μ.map (fun w => (X w, Y w))
    (Audit.A10234s34.expX1X2Y1Y2 p q ν = ∫ z : Ω × Ω, dist (X z.1) (X z.2) * dist (Y z.1) (Y z.2) ∂μ.prod μ) ∧
    (Audit.A10234s34.expX1X2 p q ν = Audit.A10234.meanD μ X) ∧
    (Audit.A10234s34.expY1Y2 p q ν = Audit.A10234.meanD μ Y) ∧
    (Audit.A10234s34.expX1X2Y1Y3 p q ν = ∫ z : Ω × Ω × Ω, dist (X z.1) (X z.2.1) * dist (Y z.1) (Y z.2.2) ∂μ.prod (μ.prod μ)) := by
  have hXY : Measurable (fun w => (X w, Y w)) := hX.prodMk hY
  haveI : MeasureTheory.IsProbabilityMeasure (μ.map (fun w => (X w, Y w))) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  have hpair_map :
      (μ.map (fun w => (X w, Y w))).prod (μ.map (fun w => (X w, Y w))) =
        (μ.prod μ).map (Prod.map (fun w => (X w, Y w)) (fun w => (X w, Y w))) :=
    MeasureTheory.Measure.map_prod_map μ μ hXY hXY
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Audit.A10234s34.expX1X2Y1Y2 Audit.A10234s34.pairMeasure
    have hc : Continuous (fun w : Audit.A10234.Pairs p q × Audit.A10234.Pairs p q =>
        ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖) := by fun_prop
    rw [hpair_map, MeasureTheory.integral_map (hXY.prodMap hXY).aemeasurable hc.aestronglyMeasurable]
    simp [dist_eq_norm]
  · unfold Audit.A10234s34.expX1X2 Audit.A10234s34.pairMeasure Audit.A10234.meanD
    have hc : Continuous (fun w : Audit.A10234.Pairs p q × Audit.A10234.Pairs p q =>
        ‖w.1.1 - w.2.1‖) := by fun_prop
    rw [hpair_map, MeasureTheory.integral_map (hXY.prodMap hXY).aemeasurable hc.aestronglyMeasurable]
    simp
  · unfold Audit.A10234s34.expY1Y2 Audit.A10234s34.pairMeasure Audit.A10234.meanD
    have hc : Continuous (fun w : Audit.A10234.Pairs p q × Audit.A10234.Pairs p q =>
        ‖w.1.2 - w.2.2‖) := by fun_prop
    rw [hpair_map, MeasureTheory.integral_map (hXY.prodMap hXY).aemeasurable hc.aestronglyMeasurable]
    simp
  · unfold Audit.A10234s34.expX1X2Y1Y3 Audit.A10234s34.tripleMeasure Audit.A10234s34.pairMeasure
    let f := fun w => (X w, Y w)
    have hf : Measurable f := hXY
    have htriple_map :
        ((μ.map f).prod (μ.map f)).prod (μ.map f) =
          ((μ.prod μ).prod μ).map (Prod.map (Prod.map f f) f) := by
      rw [MeasureTheory.Measure.map_prod_map μ μ hf hf,
        MeasureTheory.Measure.map_prod_map (μ.prod μ) μ (hf.prodMap hf) hf]
    have hc : Continuous (fun w : (Audit.A10234.Pairs p q × Audit.A10234.Pairs p q) × Audit.A10234.Pairs p q =>
        ‖w.1.1.1 - w.1.2.1‖ * ‖w.1.1.2 - w.2.2‖) := by fun_prop
    rw [htriple_map, MeasureTheory.integral_map ((hf.prodMap hf).prodMap hf).aemeasurable hc.aestronglyMeasurable]
    have hmp : MeasureTheory.MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := Ω) (γ := Ω))
        ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) :=
      MeasureTheory.measurePreserving_prodAssoc μ μ μ
    rw [← hmp.integral_comp' (g := fun z : Ω × Ω × Ω => dist (X z.1) (X z.2.1) * dist (Y z.1) (Y z.2.2))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [f, dist_eq_norm]
    rfl

theorem solution : Audit.A10234.claim_34 ↔ Audit.A10234s34.claim_1 := by
  constructor
  · intro h p q hp hq μ hμ hX2 hY2
    have hX : Measurable (Prod.fst : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)) := measurable_fst
    have hY : Measurable (Prod.snd : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) := measurable_snd
    have hMX : MeasureTheory.MemLp Prod.fst 2 μ := (memLp_two_iff_int_sq μ hX).mpr hX2
    have hMY : MeasureTheory.MemLp Prod.snd 2 μ := (memLp_two_iff_int_sq μ hY).mpr hY2
    rcases h p q hp hq _ μ hμ Prod.fst Prod.snd hX hY hMX hMY with ⟨h1, _, _, h4⟩
    refine ⟨h1, ?_⟩
    have hpv := popV2_eq_dCovSq μ Prod.fst Prod.snd hX hY
    have hmaps := exp_terms_map μ Prod.fst Prod.snd hX hY
    have hid : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) => (w.1, w.2)) = id := rfl
    simp only [hid, MeasureTheory.Measure.map_id] at hpv hmaps
    rw [← hpv, hmaps.1, hmaps.2.1, hmaps.2.2.1, hmaps.2.2.2]
    exact h4
  · intro h p q hp hq Ω _ μ hμ X Y hX hY hMX hMY
    have hX2 : MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) μ := (memLp_two_iff_int_sq μ hX).mp hMX
    have hY2 : MeasureTheory.Integrable (fun ω => ‖Y ω‖ ^ 2) μ := (memLp_two_iff_int_sq μ hY).mp hMY
    refine ⟨int_prod_of_sq μ hX hY hX2 hY2, int_L_of_sq μ hX hY hX2 hY2, int_M_of_sq μ hX hY hX2 hY2, ?_⟩
    have hXY : Measurable (fun w => (X w, Y w)) := hX.prodMk hY
    let ν := μ.map (fun w => (X w, Y w))
    haveI : MeasureTheory.IsProbabilityMeasure ν :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr hμ
    have hX2' : MeasureTheory.Integrable (fun z => ‖z.1‖ ^ 2) ν := by
      rw [MeasureTheory.integrable_map_measure (by continuity : Continuous _).aestronglyMeasurable hXY.aemeasurable]
      exact hX2
    have hY2' : MeasureTheory.Integrable (fun z => ‖z.2‖ ^ 2) ν := by
      rw [MeasureTheory.integrable_map_measure (by continuity : Continuous _).aestronglyMeasurable hXY.aemeasurable]
      exact hY2
    have h4 := (h p q hp hq ν inferInstance hX2' hY2').2
    have hpv := popV2_eq_dCovSq μ X Y hX hY
    have hmaps := exp_terms_map μ X Y hX hY
    rw [hpv, h4, hmaps.1, hmaps.2.1, hmaps.2.2.1, hmaps.2.2.2]

end Sub.S10234s34
