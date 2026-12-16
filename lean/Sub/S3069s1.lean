import Mathlib
import Audit.A3069
import Audit.A3069s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3069s1

theorem solution : Audit.A3069.claim_1 ↔ Audit.A3069s1.claim_1 := by
  constructor
  · intro h
    intro Ω X Y Z _ _ _ _ P _ U V f hU hV hf
    have hENN := h P U V f hU hV hf
    exact (fun _ => le_refl _) hENN
  · intro h
    intro Ω X Y Z _ _ _ _ μ _ Xrv Yrv f hX hY hf
    have hgen := h Ω X Y Z μ Xrv Yrv f hX hY hf
    refine (fun _ => ?_) hgen
    unfold Audit.A3069.mutualInfo
    apply iSup_le
    intro A
    apply iSup_le
    intro B
    let B' : Audit.A3069.FinMeasPartition Y :=
      { card := B.card
        parts := fun j => f ⁻¹' B.parts j
        measurable := fun j => (B.measurable j).preimage hf
        pairwise_disjoint := by
          intro i j hij
          exact (B.pairwise_disjoint hij).preimage f
        cover := by
          rw [← Set.preimage_iUnion, B.cover, Set.preimage_univ] }
    have key : Audit.A3069.mutualInfoPart μ Xrv (f ∘ Yrv) A B
        = Audit.A3069.mutualInfoPart μ Xrv Yrv A B' := rfl
    rw [key]
    exact le_iSup_of_le A (le_iSup_of_le B' le_rfl)

end Sub.S3069s1
