import Mathlib
import Audit.A3066
import Audit.A3066s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3066s3

open Audit.A3066 Audit.A3066s3 MeasureTheory Set
universe v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

noncomputable def label (P : Set Ω) : Ω → ℝ := P.indicator (fun _ => 1)

theorem label_one (P : Set Ω) : {w | label P w = 1} = P := by
  ext w; by_cases h : w ∈ P <;> simp [label,h]

theorem label_zero (P : Set Ω) : {w | label P w = 0} = Pᶜ := by
  ext w; by_cases h : w ∈ P <;> simp [label,h]

theorem label_values (P : Set Ω) (w : Ω) : label P w = 0 ∨ label P w = 1 := by
  by_cases h : w ∈ P <;> simp [label,h]

theorem label_integral (μ : Measure Ω) (P : Set Ω) (hp : MeasurableSet P) (g : Ω → ℝ) :
    ∫ w, label P w * g w ∂μ = ∫ w in P, g w ∂μ := by
  rw [← integral_indicator hp]
  congr 1
  ext w
  by_cases h : w ∈ P <;> simp [label,h]

theorem label_int (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Set Ω) (hp : MeasurableSet P) :
    Integrable (label P) μ :=
  (integrable_const 1).indicator hp

theorem calibrated_tests (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → Score) (hs : Measurable s) (P : Set Ω) (hp : MeasurableSet P)
    (cal : PerfectlyCalibrated μ (fun w => valS (s w)) (label P))
    (f : Score → ℝ) (hf : testS f) :
    (∫ p, f p ∂(μ.restrict P).map s) = (∫ p, valS p * f p ∂μ.map s) := by
  let H := fun w => valS (s w)
  let F := fun w => f (s w)
  let m := MeasurableSpace.comap H inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ :=
    measurable_iff_comap_le.mp (scoreTest.1.comp hs)
  have hmH : Measurable[m] H := measurable_iff_comap_le.mpr le_rfl
  have hms : Measurable[m] s := hmH.subtype_mk (h := fun w => (s w).property)
  have hf' : StronglyMeasurable[m] F := (hf.1.comp hms).stronglyMeasurable
  have hInt : Integrable F μ := Integrable.of_bound (hf.1.comp hs).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => hf.2 (s w))
  have hprod : Integrable (label P * F) μ := by
    have hId : label P * F = P.indicator F := by
      ext w; by_cases h : w ∈ P <;> simp [label,h]
    rw [hId]; exact hInt.indicator hp
  have c := condExp_mul_of_stronglyMeasurable_right hf' hprod (label_int μ P hp)
  rw [integral_map hs.aemeasurable hf.1.aestronglyMeasurable,
      integral_map (f := fun p => valS p * f p) hs.aemeasurable (scoreTest.1.mul hf.1).aestronglyMeasurable,
      ← label_integral μ P hp]
  change (∫ w, (label P * F) w ∂μ) = _
  rw [← integral_condExp hm]
  exact integral_congr_ae (c.trans (cal.mul (Filter.EventuallyEq.refl _ F)))

theorem tests_calibrated (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → Score) (hs : Measurable s) (P : Set Ω) (hp : MeasurableSet P)
    (bal : ∀ f, testS f →
      (∫ p, f p ∂(μ.restrict P).map s) = (∫ p, valS p * f p ∂μ.map s)) :
    PerfectlyCalibrated μ (fun w => valS (s w)) (label P) := by
  let H := fun w => valS (s w)
  let m := MeasurableSpace.comap H inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := measurable_iff_comap_le.mp (scoreTest.1.comp hs)
  have hmH : Measurable[m] H := measurable_iff_comap_le.mpr le_rfl
  have hH : Integrable H μ := Integrable.of_bound (scoreTest.1.comp hs).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => scoreTest.2 (s w))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (label_int μ P hp)
    (fun _ _ _ => hH.integrableOn) ?_ hmH.aestronglyMeasurable).symm
  intro S hS _
  obtain ⟨U,hU,rfl⟩ := hS
  let f := (valS ⁻¹' U).indicator (fun _ => (1:ℝ))
  have hf : testS f := by
    refine ⟨measurable_const.indicator (hU.preimage scoreTest.1),fun p => ?_⟩
    by_cases hu : valS p ∈ U <;> simp [f, Set.indicator,hu]
  have eq := bal f hf
  rw [integral_map hs.aemeasurable hf.1.aestronglyMeasurable,
      integral_map (f := fun p => valS p * f p) hs.aemeasurable (scoreTest.1.mul hf.1).aestronglyMeasurable,
      ← label_integral μ P hp] at eq
  have hUs : MeasurableSet (H ⁻¹' U) := hm _ ⟨U,hU,rfl⟩
  have restrict (g : Ω → ℝ) :
      (H ⁻¹' U).indicator g = fun w => g w * f (s w) := by
    ext w
    by_cases h : H w ∈ U
    · rw [indicator_of_mem (show w ∈ H ⁻¹' U from h),show f (s w) = 1 from indicator_of_mem (show s w ∈ valS ⁻¹' U from h) (fun _ => (1:ℝ)),mul_one]
    · rw [indicator_of_notMem (show w ∉ H ⁻¹' U from h),show f (s w) = 0 from indicator_of_notMem (show s w ∉ valS ⁻¹' U from h) (fun _ => (1:ℝ)),mul_zero]
  rw [← integral_indicator hUs,← integral_indicator hUs,restrict,restrict]
  exact eq.symm

theorem mass (μ : Measure Ω) (s : Ω → Score) (hs : Measurable s) (P : Set Ω) :
    (∫ _ : Score, (1:ℝ) ∂(μ.restrict P).map s) = μ.real P := by
  rw [integral_map (f := fun _ => (1:ℝ)) hs.aemeasurable measurable_const.aestronglyMeasurable,
    setIntegral_const, smul_eq_mul,mul_one]

theorem dataEq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → Score) (hs : Measurable s) (P : Set Ω) (hp : MeasurableSet P)
    (h : Law) (hm : μ.map s = h.m) (hy : (μ.restrict P).map s = h.y) :
    positiveRate μ (label P) = h.u ∧
    generalizedFalsePositive μ (fun w => valS (s w)) (label P) = fp h ∧
    generalizedFalseNegative μ (fun w => valS (s w)) (label P) = fnr h ∧
    (∫ w, valS (s w) ∂μ) = avg h ∧ (∫ w, (valS (s w)) ^ 2 ∂μ) = secondS h := by
  have base : μ.real P = h.u := by rw [← mass μ s hs P,hy,h.base]
  have av : (∫ w, valS (s w) ∂μ) = avg h := by
    rw [avg,← hm,integral_map hs.aemeasurable scoreTest.1.aestronglyMeasurable]
  have poshit : (∫ w in P, valS (s w) ∂μ) = hit h := by
    rw [hit,← hy,integral_map hs.aemeasurable scoreTest.1.aestronglyMeasurable]
  have int : Integrable (fun w => valS (s w)) μ :=
    Integrable.of_bound (scoreTest.1.comp hs).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => scoreTest.2 (s w))
  refine ⟨?_,?_,?_,av,?_⟩
  · rw [positiveRate,label_one];exact base
  · rw [generalizedFalsePositive,label_zero]
    change _ / μ.real Pᶜ = _
    rw [measureReal_compl hp,show μ.real univ = 1 by simp [Measure.real],base,fp,← av,← poshit]
    have sum := integral_add_compl hp int
    rw [← sum,add_sub_cancel_left]
  · rw [generalizedFalseNegative,label_one,integral_sub (integrable_const _) int.restrict,
      setIntegral_const,smul_eq_mul,mul_one,base,poshit,fnr]
    rw [show (μ P).toReal = h.u from base]
  · rw [secondS,← hm,integral_map (f := fun p => valS p * valS p)
      hs.aemeasurable (scoreTest.1.mul scoreTest.1).aestronglyMeasurable]
    simp only [pow_two]

abbrev Joint := Score × Bool × PUnit.{v+1}

def tag (b : Bool) (p : Score) : Joint.{v} := (p,b,PUnit.unit)
def yes : Set Joint.{v} := {w | w.2.1 = true}

theorem measurableTag (b : Bool) : Measurable (tag.{v} b) :=
  measurable_id.prodMk (measurable_const.prodMk measurable_const)

theorem measurableYes : MeasurableSet yes.{v} :=
  (measurable_snd.fst) (measurableSet_singleton true)

noncomputable def realize (h : Law) : Measure Joint.{v} :=
  (h.m - h.y).map (tag false) + h.y.map (tag true)

theorem marginal (h : Law) : (realize.{v} h).map Prod.fst = h.m := by
  have : IsProbabilityMeasure h.m := h.prob
  have : IsFiniteMeasure h.y := isFiniteMeasure_of_le h.m h.sub
  rw [realize,Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst (measurableTag _),
    Measure.map_map measurable_fst (measurableTag _)]
  change (h.m - h.y).map id + h.y.map id = h.m
  rw [Measure.map_id,Measure.map_id,Measure.sub_add_cancel_of_le h.sub]

theorem posMarginal (h : Law) :
    ((realize.{v} h).restrict yes).map Prod.fst = h.y := by
  have et : tag.{v} true ⁻¹' yes = Set.univ := by ext x; simp [yes,tag]
  have ef : tag.{v} false ⁻¹' yes = ∅ := by ext x; simp [yes,tag]
  rw [realize,Measure.restrict_add,Measure.restrict_map (measurableTag _) measurableYes,
      Measure.restrict_map (measurableTag _) measurableYes,et,ef]
  simp only [Measure.restrict_empty, Measure.map_zero, zero_add, Measure.restrict_univ]
  rw [Measure.map_map measurable_fst (measurableTag _)]
  exact Measure.map_id

theorem splitLaw : Audit.A3066.claim_3 → Audit.A3066s3.claim_1.{v} := by
  intro main Ω inst μ prob h y hh hy score binary lo hi cal
  let s := fun w => (⟨h w,score w⟩ : Score)
  have hs : Measurable s := hh.subtype_mk
  let P := {w | y w = 1}
  have hp : MeasurableSet P := hy (measurableSet_singleton 1)
  have ey : y = label P := by
    funext w
    rcases binary w with h0 | h1
    · simp [P,label,h0]
    · simp [P,label,h1]
  rw [ey] at lo hi cal ⊢
  have bal := calibrated_tests μ s hs P hp cal
  have zprob : IsProbabilityMeasure (μ.map s) := by
    constructor
    rw [Measure.map_apply hs MeasurableSet.univ]
    simp
  let z : Law := {
    m := μ.map s
    y := (μ.restrict P).map s
    sub := Measure.map_mono Measure.restrict_le_self hs
    prob := zprob
    u := positiveRate μ (label P)
    pos := lo
    lt := hi
    base := by rw [mass μ s hs P,positiveRate,label_one]; rfl
    gap := 0
    upper := fun f hf => by rw [bal f hf,sub_self]
    attain := ⟨valS,scoreTest,by rw [bal valS scoreTest,sub_self]⟩
  }
  obtain ⟨a,b,c,d,e⟩ := dataEq μ s hs P hp z rfl rfl
  obtain ⟨u,w⟩ := main z rfl
  change generalizedFalsePositive μ (fun w => valS (s w)) (label P) =
      ((∫ w, valS (s w) ∂μ) - (∫ w, (valS (s w)) ^ 2 ∂μ)) / (1 - positiveRate μ (label P)) ∧
    generalizedFalseNegative μ (fun w => valS (s w)) (label P) =
      ((∫ w, valS (s w) ∂μ) - (∫ w, (valS (s w)) ^ 2 ∂μ)) / positiveRate μ (label P)
  rw [b,c,a,d,e,u,w]
  constructor <;> ring

theorem solution : Audit.A3066.claim_3 ↔ Audit.A3066s3.claim_1.{v} := by
  refine ⟨splitLaw,?_⟩
  intro main h hg
  let μ := realize.{v} h
  let s : Joint.{v} → Score := Prod.fst
  have hs : Measurable s := measurable_fst
  have hm : μ.map s = h.m := marginal h
  have hy : (μ.restrict yes).map s = h.y := posMarginal h
  have prob : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (μ.map s) := hm.symm ▸ h.prob
    exact Measure.isProbabilityMeasure_of_map hs.aemeasurable
  obtain ⟨a,b,c,d,e⟩ := dataEq μ s hs yes measurableYes h hm hy
  have cal : PerfectlyCalibrated μ (fun w => valS (s w)) (label yes) := by
    apply tests_calibrated μ s hs yes measurableYes
    intro f hf
    have bound := dual h f hf
    rw [hg, abs_nonpos_iff,sub_eq_zero] at bound
    rw [hm,hy,bound]
  have calcRates := main μ (fun w => valS (s w)) (label yes)
    (scoreTest.1.comp hs) (measurable_const.indicator measurableYes)
    (fun w => (s w).property) (label_values yes) (by rw [a]; exact h.pos)
    (by rw [a]; exact h.lt) cal
  rw [b,c,a,d,e] at calcRates
  rw [calcRates.1,calcRates.2]
  constructor <;> ring

end Sub.S3066s3
