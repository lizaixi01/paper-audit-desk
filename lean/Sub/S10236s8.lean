import Mathlib
import Audit.A10236
import Audit.A10236s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s8

open MeasureTheory ProbabilityTheory Audit.A10236 Audit.A10236s8

private theorem normal8 : stdNormal = realNormal := by
  unfold stdNormal realNormal
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1
  funext x
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [div_eq_mul_inv, mul_comm]

private theorem box8 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (ξ : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (ξ i))
    (hi : MutuallyIndep P ξ) (hl : ∀ i, P.map (ξ i) = chiSqOne) :
    P.map (fun w i => ξ i w) = Measure.pi (fun _ : Fin n => chiSqOne) := by
  have : IsFiniteMeasure chiSqOne := by
    rw [chiSqOne, normal8, realNormal]
    infer_instance
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr hm) (.univ_pi hs)]
  have he : (fun w i => ξ i w) ⁻¹' (Set.univ.pi s) = ⋂ i, ξ i ⁻¹' s i := by
    ext w
    simp
  rw [he, hi s hs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (hm i) (hs i), hl i]

private theorem square8 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (z : Ω → Col n) (hz : chiSquares μ z) :
    μ.map (fun w i => (z w i)^2) = Measure.pi (fun _ : Fin n => chiSqOne) := by
  have hm : ∀ i, AEMeasurable (fun w => z w i) μ := fun i => (hz.1 i).aemeasurable
  have hj : μ.map z = Measure.pi (fun _ : Fin n => realNormal) := by
    refine (hz.2.map_fun_eq_pi_map hm).trans ?_
    congr 1
    funext i
    exact (hz.1 i).map_eq
  let g : Col n → Col n := fun x i => (x i)^2
  have hg : Measurable g := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).pow_const 2
  change μ.map (g ∘ z) = _
  rw [← hg.aemeasurable.map_map_of_aemeasurable (.of_eval hm), hj, chiSqOne, normal8]
  have : IsProbabilityMeasure realNormal := by unfold realNormal; infer_instance
  exact Measure.pi_map_pi (μ := fun _ : Fin n => realNormal)
    (f := fun _ : Fin n => fun x : ℝ => x^2)
    (fun _ => (measurable_id.pow_const 2).aemeasurable)

private theorem match8 {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Ω') [IsProbabilityMeasure P]
    {n : ℕ} (z : Ω → Col n) (hz : chiSquares μ z)
    (ξ : Fin n → Ω' → ℝ) (hm : ∀ i, Measurable (ξ i))
    (hi : MutuallyIndep P ξ) (hl : ∀ i, P.map (ξ i) = chiSqOne)
    (s : Set ℝ) (hs : MeasurableSet s) :
    μ.real {w | rss (z w) / n ∈ s} =
      (P {w | (n : ℝ)⁻¹ * (∑ i, ξ i w) ∈ s}).toReal := by
  let avg : Col n → ℝ := fun x => (n : ℝ)⁻¹ * ∑ i, x i
  have ha : Measurable avg := by unfold avg; fun_prop
  have ht := hs.preimage ha
  have hmz : AEMeasurable (fun w i => (z w i)^2) μ :=
    .of_eval fun i => (hz.1 i).aemeasurable.pow_const 2
  have h := congrArg (fun ν : Measure (Col n) => ν (avg ⁻¹' s))
    ((square8 μ z hz).trans (box8 P ξ hm hi hl).symm)
  change μ.map _ _ = P.map _ _ at h
  rw [Measure.map_apply_of_aemeasurable hmz ht, Measure.map_apply (measurable_pi_iff.mpr hm) ht] at h
  simp only [div_eq_inv_mul, rss, Measure.real]
  exact congrArg ENNReal.toReal h

private theorem coord8 {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MutuallyIndep (Measure.pi (fun _ : Fin n => ν)) (fun i w => w i) := by
  intro S hs
  let P := Measure.pi (fun _ : Fin n => ν)
  have he : (⋂ i, (fun w : Col n => w i) ⁻¹' S i) = Set.univ.pi S := by
    ext w
    simp
  rw [he, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hl : P.map (fun x => x i) = ν := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  rw [← Measure.map_apply (measurable_pi_apply i) (hs i), hl]

theorem solution : Audit.A10236.claim_8 ↔ Audit.A10236s8.claim_1 := by
  constructor
  · intro h n hn Ω _ P _ ξ hm hi hl
    let ν := fun _ : Fin n => realNormal
    have : IsProbabilityMeasure realNormal := by unfold realNormal; infer_instance
    have hc : chiSquares (Measure.pi ν) (id : Col n → Col n) := by
      refine ⟨fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval ν i).map_eq⟩, ?_⟩
      exact iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
    have hj := match8 (Measure.pi ν) P id hc ξ hm hi hl
    obtain ⟨up,dn⟩ := h (Col n) (Measure.pi ν) n hn id hc
    constructor
    · intro e he
      exact ⟨(up e he).1,(hj (Set.Ioi (1 + e)) measurableSet_Ioi).symm.le.trans
        (by simpa only [modDevA, neg_mul,Set.mem_Ioi,Set.mem_Iio,gt_iff_lt] using! (up e he).2)⟩
    · intro e he he'
      exact ⟨(dn e he he').1,(hj (Set.Iio (1 - e)) measurableSet_Iio).symm.le.trans
        (by simpa only [modDevB, neg_mul,Set.mem_Ioi,Set.mem_Iio,gt_iff_lt] using! (dn e he he').2)⟩
  · intro h Ω _ μ _ n hn z hz
    let ν := fun _ : Fin n => chiSqOne
    have : IsProbabilityMeasure chiSqOne := by
      rw [chiSqOne, normal8, realNormal]
      exact (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal 0 1) (f := fun x : ℝ => x^2)
        (measurable_id.pow_const 2).aemeasurable).mpr inferInstance
    let ξ := fun (i : Fin n) (w : Col n) => w i
    have hl : ∀ i, (Measure.pi ν).map (ξ i) = chiSqOne :=
      fun i => (measurePreserving_eval ν i).map_eq
    have hj := match8 μ (Measure.pi ν) z hz ξ measurable_pi_apply (coord8 chiSqOne) hl
    obtain ⟨up,dn⟩ := h n hn (Measure.pi ν) ξ measurable_pi_apply (coord8 chiSqOne) hl
    constructor
    · intro e he
      exact ⟨(up e he).1,(hj (Set.Ioi (1 + e)) measurableSet_Ioi).le.trans
        (by simpa only [modDevA, neg_mul,Set.mem_Ioi,Set.mem_Iio,gt_iff_lt] using! (up e he).2)⟩
    · intro e he he'
      exact ⟨(dn e he he').1,(hj (Set.Iio (1 - e)) measurableSet_Iio).le.trans
        (by simpa only [modDevB, neg_mul,Set.mem_Ioi,Set.mem_Iio,gt_iff_lt] using! (dn e he he').2)⟩

end Sub.S10236s8
