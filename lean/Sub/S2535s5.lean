import Mathlib
import Audit.A2535
import Audit.A2535s5

set_option autoImplicit false

namespace Sub.S2535s5

theorem solution : Audit.A2535.claim_5 ↔ Audit.A2535s5.claim_1 := by
  refine ⟨fun _ => ?_, fun _ => Audit.A2535.prove_claim_5⟩
  unfold Audit.A2535s5.claim_1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · ext x
    simp [Audit.A2535s5.dimacsClauses, Audit.A2535s5.formulaF, Audit.A2535s5.textualClauses, Audit.A2535s5.varA, Audit.A2535s5.varB, Audit.A2535s5.varC, Audit.A2535s5.varD] <;> tauto
  · decide
  · refine ⟨by decide, ?_⟩
    intro D hD hneg
    have hcases : D = {1, 2, -3} ∨ D = {-1, -2, 3} ∨ D = {2, 3, -4} ∨ D = {-2, -3, 4} ∨ D = {1, 3, 4} ∨ D = {-1, -3, -4} ∨ D = {-1, 2, 4} ∨ D = {1, -2, -4} := by
      simpa [Audit.A2535s5.formulaF, Audit.A2535s5.textualClauses, Audit.A2535s5.varA, Audit.A2535s5.varB, Audit.A2535s5.varC, Audit.A2535s5.varD] using hD
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold Audit.A2535s5.asymTaut
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -2) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 3) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := -4) (by decide) (by decide)
    · exact absurd hneg (by decide)
    · exact absurd hneg (by decide)
    · exact absurd hneg (by decide)
    · unfold Audit.A2535s5.asymTaut
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -3) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -4) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := -2) (by decide) (by decide)
    · exact absurd hneg (by decide)
    · exact absurd hneg (by decide)
    · unfold Audit.A2535s5.asymTaut
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 2) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 4) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 3) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -2) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 3) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := -4) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -3) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -4) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := -2) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 2) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 4) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 3) (by decide) (by decide)
  · unfold Audit.A2535s5.asymTaut
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -2) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 3) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := -4) (by decide) (by decide)
  · unfold Audit.A2535s5.asymTaut
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -3) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -4) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := -2) (by decide) (by decide)
  · unfold Audit.A2535s5.asymTaut
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 2) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 4) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 3) (by decide) (by decide)
  · decide
  · rfl
  · refine ⟨by decide, ?_⟩
    intro D hD hneg
    have hcases : D = {-1} ∨ D = {1, 2, -3} ∨ D = {-1, -2, 3} ∨ D = {2, 3, -4} ∨ D = {-2, -3, 4} ∨ D = {-1, -3, -4} ∨ D = {1, 3, 4} ∨ D = {1, -2, -4} := by
      simp [Audit.A2535s5.afterDeletion, Audit.A2535s5.afterFirstAddition, Audit.A2535s5.formulaF, Audit.A2535s5.textualClauses, Audit.A2535s5.varA, Audit.A2535s5.varB, Audit.A2535s5.varC, Audit.A2535s5.varD] at hD ⊢ <;> tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hneg (by decide)
    · exact absurd hneg (by decide)
    · unfold Audit.A2535s5.asymTaut
      refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 1) (by decide) (by decide)
    · exact absurd hneg (by decide)
    · unfold Audit.A2535s5.asymTaut
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -1) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -2) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 3) (by decide) (by decide)
    · exact absurd hneg (by decide)
    · exact absurd hneg (by decide)
    · unfold Audit.A2535s5.asymTaut
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -1) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -2) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 4) (by decide) ?_
      refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 3) (by decide) (by decide)
  · refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -1) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := 2) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.propagate (l := -4) (by decide) ?_
    refine Audit.A2535s5.UpDerivesEmpty.conflictingUnits (l := 3) (by decide) (by decide)
  · simp [Audit.A2535s5.afterEmptyAddition]

end Sub.S2535s5
