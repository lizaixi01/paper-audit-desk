import Mathlib
import Audit.A3235
import Audit.A3235s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s43

open MeasureTheory Audit.A3235 Audit.A3235s43

private theorem derivative_form (f : ℝ → ℝ) :
    completelyR f ↔ IsCompletelyMonotonicOnPos f := by
  constructor
  · intro h
    exact ⟨fun k t ht => (h k t ht).1.differentiableWithinAt, fun k t ht => (h k t ht).2⟩
  · intro h k t ht
    exact ⟨(h.1 k t ht).differentiableAt (isOpen_Ioi.mem_nhds ht), h.2 k t ht⟩

private theorem transform_form (f : ℝ → ℝ) :
    (∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 ≤ u) ∧ hasLaplaceR f σ) ↔
        IsLaplaceTransformOfNondecreasingMeasure f := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨σ.map Real.toNNReal, ?_⟩
    intro t ht
    have hmap : AEMeasurable Real.toNNReal σ := continuous_real_toNNReal.measurable.aemeasurable
    have hm : AEStronglyMeasurable (laplaceKernel t) (σ.map Real.toNNReal) := by
      have hc : Continuous (laplaceKernel t) :=
        (continuous_const.mul NNReal.continuous_coe).neg.rexp
      exact hc.aestronglyMeasurable
    have he : (fun u : ℝ => Real.exp (-t * u)) =ᵐ[σ] laplaceKernel t ∘ Real.toNNReal := by
      filter_upwards [hσ] with u hu
      simp only [Function.comp_apply, laplaceKernel, Real.coe_toNNReal _ hu, neg_mul]
    rw [integrable_map_measure hm hmap, integral_map hmap hm]
    exact ⟨(h t ht).1.congr he, (h t ht).2.trans (integral_congr_ae he)⟩
  · rintro ⟨σ, h⟩
    have hmap : AEMeasurable (fun s : NNReal => (s : ℝ)) σ :=
      NNReal.continuous_coe.measurable.aemeasurable
    refine ⟨σ.map (fun s : NNReal => (s : ℝ)), ?_, ?_⟩
    · apply (ae_map_iff hmap measurableSet_Ici).mpr
      exact Filter.Eventually.of_forall (fun s => s.property)
    · intro t ht
      have hm : AEStronglyMeasurable (fun u : ℝ => Real.exp (-t * u))
          (σ.map (fun s : NNReal => (s : ℝ))) :=
        (continuous_const.mul continuous_id).rexp.aestronglyMeasurable
      rw [integrable_map_measure hm hmap, integral_map hmap hm]
      have he : (fun u : ℝ => Real.exp (-t * u)) ∘ (fun s : NNReal => (s : ℝ)) = laplaceKernel t := by
        funext s
        simp only [laplaceKernel, Function.comp_apply, neg_mul]
      rw [he]
      exact ⟨(h t ht).1, by simpa only [laplaceKernel, neg_mul] using (h t ht).2⟩

theorem solution : Audit.A3235.claim_43 ↔ Audit.A3235s43.claim_1 := by
  unfold Audit.A3235.claim_43 Audit.A3235s43.claim_1
  exact forall_congr' fun f => iff_congr (derivative_form f) (transform_form f)

end Sub.S3235s43
