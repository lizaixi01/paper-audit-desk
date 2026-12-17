import Mathlib
import Audit.A3235
import Audit.A3235s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s41

open Set Filter MeasureTheory

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3235.claim_41 ↔ Audit.A3235s41.claim_1 := by
  unfold Audit.A3235.claim_41 Audit.A3235s41.claim_1 Audit.A3235.completelyR Audit.A3235.hasLaplaceR
  refine forall_congr' (fun f => iff_congr ?_ ?_)
  · constructor
    · intro h
      exact ⟨fun k t ht => (h k t ht).1, fun k t ht => (h k t ht).2⟩
    · rintro ⟨hd,hs⟩ k t ht
      exact ⟨hd k t ht,hs k t ht⟩
  · let e : Ioi (0 : ℝ) → ℝ := Subtype.val
    have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioi
    constructor
    · rintro ⟨σ,hσ,hL⟩
      let ν := Measure.comap e σ
      have hm : Measure.map e ν = σ := by
        have hs : ∀ᵐ x ∂σ, x ∈ Ioi (0 : ℝ) := hσ
        change Measure.map (Subtype.val : Ioi (0 : ℝ) → ℝ) (Measure.comap Subtype.val σ) = σ
        rw [map_comap_subtype_coe measurableSet_Ioi, Measure.restrict_eq_self_of_ae_mem hs]
      refine ⟨ν,?_⟩
      intro t ht
      obtain ⟨hi,heq⟩ := hL t ht
      rw [← hm] at hi heq
      exact ⟨he.integrable_map_iff.mp hi,heq.trans (he.integral_map (μ := ν) (fun s : ℝ => Real.exp (-t * s)))⟩
    · rintro ⟨ν,hL⟩
      refine ⟨Measure.map e ν,he.ae_map_iff.mpr (Eventually.of_forall (fun s => s.property)),?_⟩
      intro t ht
      obtain ⟨hi,heq⟩ := hL t ht
      exact ⟨he.integrable_map_iff.mpr hi,heq.trans (he.integral_map (μ := ν) (fun s : ℝ => Real.exp (-t * s))).symm⟩

end Sub.S3235s41
