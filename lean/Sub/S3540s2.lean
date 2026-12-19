import Mathlib
import Audit.A3540
import Audit.A3540s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3540s2

open scoped Matrix

set_option maxHeartbeats 100000 in
theorem opt_eq {d : ℕ} (S : Set (Fin d → ℝ)) (hN : S.Nonempty) (hC : IsCompact S) (c : Fin d → ℝ) :
    Audit.A3540.optSolSet S c = Audit.A3540s2.wOptSet S c := by
  unfold Audit.A3540.optSolSet Audit.A3540s2.wOptSet Audit.A3540s2.zStar Audit.A3540s2.dotVec
  have hbd : BddBelow ((fun w => c ⬝ᵥ w) '' S) := (hC.image (continuous_const.dotProduct continuous_id)).bddBelow
  ext w
  change (w ∈ S ∧ ∀ u ∈ S, c ⬝ᵥ w ≤ c ⬝ᵥ u) ↔ (w ∈ S ∧ c ⬝ᵥ w = sInf ((fun w => c ⬝ᵥ w) '' S))
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨hw,le_antisymm ?_ (csInf_le hbd ⟨w,hw,rfl⟩)⟩
    apply le_csInf (hN.image _)
    rintro _ ⟨u,hu,rfl⟩
    exact h u hu
  · rintro ⟨hw,he⟩
    exact ⟨hw,fun u hu => he ▸ csInf_le hbd ⟨u,hu,rfl⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3540.claim_2 ↔ Audit.A3540s2.claim_1 := by
  unfold Audit.A3540.claim_2 Audit.A3540s2.claim_1 Audit.A3540.spoLoss Audit.A3540.optVal Audit.A3540s2.ellSPO Audit.A3540s2.qFun Audit.A3540s2.zStar Audit.A3540s2.dotVec
  constructor
  · intro h d S hn hc hv chat c
    have hh := h d S hn hc hv chat c
    rw [opt_eq S hn hc chat] at hh
    exact hh
  · intro h d S hn hc hv chat c
    have hh := h d S hn hc hv chat c
    rw [← opt_eq S hn hc chat] at hh
    exact hh

end Sub.S3540s2
