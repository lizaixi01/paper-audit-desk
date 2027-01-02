import Mathlib
import Audit.A10234
import Audit.A10234s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s27

private lemma cont_ph_fst {p q : ℕ} (t : Audit.A10234.Vec p) :
    Continuous (fun z : Audit.A10234.Pairs p q => Audit.A10234.ph (Prod.fst z) t) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_fst.inner continuous_const)))

private lemma cont_ph_snd {p q : ℕ} (s : Audit.A10234.Vec q) :
    Continuous (fun z : Audit.A10234.Pairs p q => Audit.A10234.ph (Prod.snd z) s) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_snd.inner continuous_const)))

private lemma fc_fst_map {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (t : Audit.A10234.Vec p) :
    Audit.A10234s27.characteristicFun μ X t =
      Audit.A10234.fc (μ.map (fun ω => (X ω, Y ω))) Prod.fst t := by
  unfold Audit.A10234s27.characteristicFun Audit.A10234.fc
  rw [MeasureTheory.integral_map (hX.prodMk hY).aemeasurable (cont_ph_fst (q := q) t).aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (Complex.I * ((inner ℝ t (X ω) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (X ω) t : ℝ) : ℂ))
  rw [real_inner_comm]

private lemma fc_snd_map {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (s : Audit.A10234.Vec q) :
    Audit.A10234s27.characteristicFun μ Y s =
      Audit.A10234.fc (μ.map (fun ω => (X ω, Y ω))) Prod.snd s := by
  unfold Audit.A10234s27.characteristicFun Audit.A10234.fc
  rw [MeasureTheory.integral_map (hX.prodMk hY).aemeasurable (cont_ph_snd (p := p) s).aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (Complex.I * ((inner ℝ s (Y ω) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (Y ω) s : ℝ) : ℂ))
  rw [real_inner_comm]

private lemma joint_map {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (t : Audit.A10234.Vec p) (s : Audit.A10234.Vec q) :
    Audit.A10234s27.jointCharacteristicFun μ X Y t s =
      Audit.A10234.joint (μ.map (fun ω => (X ω, Y ω))) Prod.fst Prod.snd (t, s) := by
  unfold Audit.A10234s27.jointCharacteristicFun Audit.A10234.joint
  have hc : Continuous (fun z : Audit.A10234.Pairs p q =>
      Audit.A10234.ph (Prod.fst z) t * Audit.A10234.ph (Prod.snd z) s) :=
    (cont_ph_fst t).mul (cont_ph_snd s)
  rw [MeasureTheory.integral_map (hX.prodMk hY).aemeasurable hc.aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (Complex.I * (((inner ℝ t (X ω) + inner ℝ s (Y ω)) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (X ω) t : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((inner ℝ (Y ω) s : ℝ) : ℂ))
  rw [← Complex.exp_add, real_inner_comm t (X ω), real_inner_comm s (Y ω)]
  push_cast; ring_nf

private lemma claim_27_iff_law {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (t : Audit.A10234.Vec p) (s : Audit.A10234.Vec q) :
    let ν := μ.map (fun ω => (X ω, Y ω))
    ((‖Audit.A10234s27.jointCharacteristicFun μ X Y t s -
        Audit.A10234s27.characteristicFun μ X t * Audit.A10234s27.characteristicFun μ Y s‖ ^ 2 =
      ‖∫ ω, Audit.A10234s27.centeredX μ X t ω * Audit.A10234s27.centeredY μ Y s ω ∂μ‖ ^ 2) ∧
     (‖∫ ω, Audit.A10234s27.centeredX μ X t ω * Audit.A10234s27.centeredY μ Y s ω ∂μ‖ ^ 2 ≤
      (∫ ω, ‖Audit.A10234s27.centeredX μ X t ω‖ * ‖Audit.A10234s27.centeredY μ Y s ω‖ ∂μ) ^ 2) ∧
     ((∫ ω, ‖Audit.A10234s27.centeredX μ X t ω‖ * ‖Audit.A10234s27.centeredY μ Y s ω‖ ∂μ) ^ 2 ≤
      ∫ ω, ‖Audit.A10234s27.centeredX μ X t ω‖ ^ 2 * ‖Audit.A10234s27.centeredY μ Y s ω‖ ^ 2 ∂μ) ∧
     ((∫ ω, ‖Audit.A10234s27.centeredX μ X t ω‖ ^ 2 * ‖Audit.A10234s27.centeredY μ Y s ω‖ ^ 2 ∂μ) =
      (1 - ‖Audit.A10234s27.characteristicFun μ X t‖ ^ 2) *
      (1 - ‖Audit.A10234s27.characteristicFun μ Y s‖ ^ 2)))
    ↔
    (let U := fun z : Audit.A10234.Pairs p q => Audit.A10234.ph z.1 t - Audit.A10234.fc ν Prod.fst t
     let V := fun z : Audit.A10234.Pairs p q => Audit.A10234.ph z.2 s - Audit.A10234.fc ν Prod.snd s
     ‖Audit.A10234.gap ν Prod.fst Prod.snd (t, s)‖ ^ 2 = ‖∫ z, U z * V z ∂ν‖ ^ 2 ∧
     ‖∫ z, U z * V z ∂ν‖ ^ 2 ≤ (∫ z, ‖U z‖ * ‖V z‖ ∂ν) ^ 2 ∧
     (∫ z, ‖U z‖ * ‖V z‖ ∂ν) ^ 2 ≤ (∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν) ∧
     (∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν) =
       (1 - ‖Audit.A10234.fc ν Prod.fst t‖ ^ 2) * (1 - ‖Audit.A10234.fc ν Prod.snd s‖ ^ 2)) := by
  have hXY : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have hfx := fc_fst_map μ X Y hX hY t
  have hfy := fc_snd_map μ X Y hX hY s
  have hfj := joint_map μ X Y hX hY t s
  set ν := μ.map (fun ω => (X ω, Y ω))
  let U : Audit.A10234.Pairs p q → ℂ := fun z => Audit.A10234.ph z.1 t - Audit.A10234.fc ν Prod.fst t
  let V : Audit.A10234.Pairs p q → ℂ := fun z => Audit.A10234.ph z.2 s - Audit.A10234.fc ν Prod.snd s
  have hU : Continuous U := (cont_ph_fst t).sub continuous_const
  have hV : Continuous V := (cont_ph_snd s).sub continuous_const
  have hcx : ∀ ω, Audit.A10234s27.centeredX μ X t ω = U (X ω, Y ω) := fun ω => by
    change Complex.exp (Complex.I * ((inner ℝ t (X ω) : ℝ) : ℂ)) - Audit.A10234s27.characteristicFun μ X t =
      Complex.exp (Complex.I * ((inner ℝ (X ω) t : ℝ) : ℂ)) - Audit.A10234.fc ν Prod.fst t
    rw [hfx, real_inner_comm]
  have hcy : ∀ ω, Audit.A10234s27.centeredY μ Y s ω = V (X ω, Y ω) := fun ω => by
    change Complex.exp (Complex.I * ((inner ℝ s (Y ω) : ℝ) : ℂ)) - Audit.A10234s27.characteristicFun μ Y s =
      Complex.exp (Complex.I * ((inner ℝ (Y ω) s : ℝ) : ℂ)) - Audit.A10234.fc ν Prod.snd s
    rw [hfy, real_inner_comm]
  have he1 : (∫ ω, Audit.A10234s27.centeredX μ X t ω * Audit.A10234s27.centeredY μ Y s ω ∂μ) =
      ∫ z, U z * V z ∂ν := by
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => U z * V z) := hU.mul hV
    rw [show ∫ z, U z * V z ∂ν = ∫ ω, U (X ω, Y ω) * V (X ω, Y ω) ∂μ from
      MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [hcx ω, hcy ω])
  have he2 : (∫ ω, ‖Audit.A10234s27.centeredX μ X t ω‖ * ‖Audit.A10234s27.centeredY μ Y s ω‖ ∂μ) =
      ∫ z, ‖U z‖ * ‖V z‖ ∂ν := by
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => ‖U z‖ * ‖V z‖) := hU.norm.mul hV.norm
    rw [show ∫ z, ‖U z‖ * ‖V z‖ ∂ν = ∫ ω, ‖U (X ω, Y ω)‖ * ‖V (X ω, Y ω)‖ ∂μ from
      MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [hcx ω, hcy ω])
  have he3 : (∫ ω, ‖Audit.A10234s27.centeredX μ X t ω‖ ^ 2 * ‖Audit.A10234s27.centeredY μ Y s ω‖ ^ 2 ∂μ) =
      ∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν := by
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => ‖U z‖ ^ 2 * ‖V z‖ ^ 2) := (hU.norm.pow 2).mul (hV.norm.pow 2)
    rw [show ∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν = ∫ ω, ‖U (X ω, Y ω)‖ ^ 2 * ‖V (X ω, Y ω)‖ ^ 2 ∂μ from
      MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [hcx ω, hcy ω])
  have hg : Audit.A10234s27.jointCharacteristicFun μ X Y t s -
      Audit.A10234s27.characteristicFun μ X t * Audit.A10234s27.characteristicFun μ Y s =
      Audit.A10234.gap ν Prod.fst Prod.snd (t, s) := by
    unfold Audit.A10234.gap; rw [hfj, hfx, hfy]
  dsimp only
  simp only [U, V] at he1 he2 he3
  rw [hg, hfx, hfy, he1, he2, he3]

private lemma claim_27_iff_law_A {p q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (Y : Ω → Audit.A10234.Vec q)
    (hX : Measurable X) (hY : Measurable Y) (t : Audit.A10234.Vec p) (s : Audit.A10234.Vec q) :
    let ν := μ.map (fun ω => (X ω, Y ω))
    (let U := fun i => Audit.A10234.ph (X i) t - Audit.A10234.fc μ X t
     let V := fun i => Audit.A10234.ph (Y i) s - Audit.A10234.fc μ Y s
     ‖Audit.A10234.gap μ X Y (t, s)‖ ^ 2 = ‖∫ i, U i * V i ∂μ‖ ^ 2 ∧
     ‖∫ i, U i * V i ∂μ‖ ^ 2 ≤ (∫ i, ‖U i‖ * ‖V i‖ ∂μ) ^ 2 ∧
     (∫ i, ‖U i‖ * ‖V i‖ ∂μ) ^ 2 ≤ (∫ i, ‖U i‖ ^ 2 * ‖V i‖ ^ 2 ∂μ) ∧
     (∫ i, ‖U i‖ ^ 2 * ‖V i‖ ^ 2 ∂μ) = (1 - ‖Audit.A10234.fc μ X t‖ ^ 2) * (1 - ‖Audit.A10234.fc μ Y s‖ ^ 2))
    ↔
    (let U := fun z : Audit.A10234.Pairs p q => Audit.A10234.ph z.1 t - Audit.A10234.fc ν Prod.fst t
     let V := fun z : Audit.A10234.Pairs p q => Audit.A10234.ph z.2 s - Audit.A10234.fc ν Prod.snd s
     ‖Audit.A10234.gap ν Prod.fst Prod.snd (t, s)‖ ^ 2 = ‖∫ z, U z * V z ∂ν‖ ^ 2 ∧
     ‖∫ z, U z * V z ∂ν‖ ^ 2 ≤ (∫ z, ‖U z‖ * ‖V z‖ ∂ν) ^ 2 ∧
     (∫ z, ‖U z‖ * ‖V z‖ ∂ν) ^ 2 ≤ (∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν) ∧
     (∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν) =
       (1 - ‖Audit.A10234.fc ν Prod.fst t‖ ^ 2) * (1 - ‖Audit.A10234.fc ν Prod.snd s‖ ^ 2)) := by
  have hXY : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  set ν := μ.map (fun ω => (X ω, Y ω))
  have hfx : Audit.A10234.fc ν Prod.fst t = Audit.A10234.fc μ X t := by
    unfold Audit.A10234.fc; exact MeasureTheory.integral_map hXY.aemeasurable (cont_ph_fst t).aestronglyMeasurable
  have hfy : Audit.A10234.fc ν Prod.snd s = Audit.A10234.fc μ Y s := by
    unfold Audit.A10234.fc; exact MeasureTheory.integral_map hXY.aemeasurable (cont_ph_snd s).aestronglyMeasurable
  have hfj : Audit.A10234.joint ν Prod.fst Prod.snd (t, s) = Audit.A10234.joint μ X Y (t, s) := by
    unfold Audit.A10234.joint
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => Audit.A10234.ph z.1 t * Audit.A10234.ph z.2 s) :=
      (cont_ph_fst t).mul (cont_ph_snd s)
    exact MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable
  let U : Audit.A10234.Pairs p q → ℂ := fun z => Audit.A10234.ph z.1 t - Audit.A10234.fc ν Prod.fst t
  let V : Audit.A10234.Pairs p q → ℂ := fun z => Audit.A10234.ph z.2 s - Audit.A10234.fc ν Prod.snd s
  have hU : Continuous U := (cont_ph_fst t).sub continuous_const
  have hV : Continuous V := (cont_ph_snd s).sub continuous_const
  have he1 : (∫ z, U z * V z ∂ν) = ∫ i, (Audit.A10234.ph (X i) t - Audit.A10234.fc μ X t) * (Audit.A10234.ph (Y i) s - Audit.A10234.fc μ Y s) ∂μ := by
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => U z * V z) := hU.mul hV
    rw [MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun i => by simp [U, V, hfx, hfy])
  have he2 : (∫ z, ‖U z‖ * ‖V z‖ ∂ν) = ∫ i, ‖Audit.A10234.ph (X i) t - Audit.A10234.fc μ X t‖ * ‖Audit.A10234.ph (Y i) s - Audit.A10234.fc μ Y s‖ ∂μ := by
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => ‖U z‖ * ‖V z‖) := hU.norm.mul hV.norm
    rw [MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun i => by simp [U, V, hfx, hfy])
  have he3 : (∫ z, ‖U z‖ ^ 2 * ‖V z‖ ^ 2 ∂ν) = ∫ i, ‖Audit.A10234.ph (X i) t - Audit.A10234.fc μ X t‖ ^ 2 * ‖Audit.A10234.ph (Y i) s - Audit.A10234.fc μ Y s‖ ^ 2 ∂μ := by
    have hc : Continuous (fun z : Audit.A10234.Pairs p q => ‖U z‖ ^ 2 * ‖V z‖ ^ 2) := (hU.norm.pow 2).mul (hV.norm.pow 2)
    rw [MeasureTheory.integral_map hXY.aemeasurable hc.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun i => by simp [U, V, hfx, hfy])
  have hg : Audit.A10234.gap ν Prod.fst Prod.snd (t, s) = Audit.A10234.gap μ X Y (t, s) := by
    unfold Audit.A10234.gap; rw [hfj, hfx, hfy]
  dsimp only
  simp only [U, V] at he1 he2 he3
  rw [hg, he1, he2, he3, hfx, hfy]

theorem solution : Audit.A10234.claim_27 ↔ Audit.A10234s27.claim_1 := by
  constructor
  · intro h Ω _ μ hμ p q hp hq X Y hX hY hFFM t s
    have hXY : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    let ν := μ.map (fun ω => (X ω, Y ω))
    haveI : MeasureTheory.IsProbabilityMeasure ν :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr hμ
    have hIX : MeasureTheory.Integrable Prod.fst ν := by
      rw [MeasureTheory.integrable_map_measure measurable_fst.aestronglyMeasurable hXY.aemeasurable]
      change MeasureTheory.Integrable X μ
      rw [← MeasureTheory.integrable_norm_iff hX.aestronglyMeasurable]
      exact hFFM.1
    have hIY : MeasureTheory.Integrable Prod.snd ν := by
      rw [MeasureTheory.integrable_map_measure measurable_snd.aestronglyMeasurable hXY.aemeasurable]
      change MeasureTheory.Integrable Y μ
      rw [← MeasureTheory.integrable_norm_iff hY.aestronglyMeasurable]
      exact hFFM.2
    have hres := h p q hp hq (Audit.A10234.Pairs p q) ν inferInstance Prod.fst Prod.snd
      measurable_fst measurable_snd hIX hIY t s
    exact (claim_27_iff_law μ X Y hX hY t s).mpr hres
  · intro h p q hp hq Ω _ μ hμ X Y hX hY hIX hIY t s
    have hXY : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    let hPairMS : MeasurableSpace (Audit.A10234.Pairs p q) := Prod.instMeasurableSpace
    letI hLiftMS : MeasurableSpace (ULift (Audit.A10234.Pairs p q)) :=
      @MeasurableSpace.comap (ULift (Audit.A10234.Pairs p q)) (Audit.A10234.Pairs p q) ULift.down hPairMS
    let f : Ω → ULift (Audit.A10234.Pairs p q) := fun ω => ULift.up (X ω, Y ω)
    have hf : Measurable f := by
      rw [measurable_iff_comap_le]
      change @MeasurableSpace.comap Ω (ULift (Audit.A10234.Pairs p q)) f hLiftMS ≤ _
      rw [show hLiftMS = MeasurableSpace.comap ULift.down hPairMS from rfl, MeasurableSpace.comap_comp]
      exact hXY.comap_le
    let ν := μ.map f
    have hν : MeasureTheory.IsProbabilityMeasure ν :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hμ
    haveI := hν
    let X' : ULift (Audit.A10234.Pairs p q) → Audit.A10234.Vec p := fun z => z.down.1
    let Y' : ULift (Audit.A10234.Pairs p q) → Audit.A10234.Vec q := fun z => z.down.2
    have hdown : Measurable (ULift.down : ULift (Audit.A10234.Pairs p q) → Audit.A10234.Pairs p q) :=
      comap_measurable (m := hPairMS) ULift.down
    have hX' : Measurable X' := measurable_fst.comp hdown
    have hY' : Measurable Y' := measurable_snd.comp hdown
    have hFFM' : Audit.A10234s27.finiteFirstMoments ν X' Y' := by
      refine ⟨?_, ?_⟩
      · rw [MeasureTheory.integrable_map_measure hX'.norm.aestronglyMeasurable hf.aemeasurable]
        exact hIX.norm
      · rw [MeasureTheory.integrable_map_measure hY'.norm.aestronglyMeasurable hf.aemeasurable]
        exact hIY.norm
    have hres := h ν p q hp hq X' Y' hX' hY' hFFM' t s
    have hmap_eq : ν.map (fun z => (X' z, Y' z)) = μ.map (fun ω => (X ω, Y ω)) := by
      rw [MeasureTheory.Measure.map_map (hX'.prodMk hY') hf]; rfl
    have hlaw := (claim_27_iff_law ν X' Y' hX' hY' t s).mp hres
    dsimp only at hlaw
    rw [hmap_eq] at hlaw
    exact (claim_27_iff_law_A μ X Y hX hY t s).mpr hlaw

end Sub.S10234s27
