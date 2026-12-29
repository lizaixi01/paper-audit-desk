import Mathlib
import Audit.A3540
import Audit.A3540s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3540s3

open Audit.A3540 Audit.A3540s3

private theorem argmin {d : ℕ} {S : Set (Fin d → ℝ)} (hc : IsCompact S)
    (c : Fin d → ℝ) : optSolSet S c = WStarFun S c := by
  have ct : Continuous (fun w => dotProd c w) := by
    unfold dotProd
    fun_prop
  have hb := (hc.image ct).bddBelow
  ext w
  change (w ∈ S ∧ ∀ u ∈ S, dotProd c w ≤ dotProd c u) ↔
    (w ∈ S ∧ dotProd c w = sInf ((fun u => dotProd c u) '' S))
  refine and_congr_right fun hw => ⟨fun h => ?_,fun h u hu => ?_⟩
  · apply le_antisymm
    · refine le_csInf ⟨_, w, hw, rfl⟩ ?_
      rintro _ ⟨u,hu,rfl⟩
      exact h u hu
    · exact csInf_le hb ⟨w, hw, rfl⟩
  · exact h.le.trans (csInf_le hb ⟨u, hu, rfl⟩)

theorem solution : Audit.A3540.claim_3 ↔ Audit.A3540s3.claim_1 := by
  constructor
  · intro h d S f c hn hc hv hf
    have ho : isOracle S f := fun x => by rw [argmin hc]; exact hf x
    simpa only [spoLoss, argmin hc, spoPlusLoss, isSubgrad, ellSPOFun, ellSPOPlusFun,
      isSubgradAt, optVal, supportFun, zStarFun, suppFun, dotProd, dotProduct, ge_iff_le, two_smul ℝ, two_smul ℕ] using h d S f hn hc hv ho c
  · intro h d S f hn hc hv hf c
    have ho : ∀ x, f x ∈ WStarFun S x := fun x => by rw [← argmin hc]; exact hf x
    simpa only [spoLoss, argmin hc, spoPlusLoss, isSubgrad, ellSPOFun, ellSPOPlusFun,
      isSubgradAt, optVal, supportFun, zStarFun, suppFun, dotProd, dotProduct, ge_iff_le, two_smul ℝ, two_smul ℕ] using h d S f c hn hc hv ho

end Sub.S3540s3
