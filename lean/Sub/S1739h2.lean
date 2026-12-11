import Mathlib
import Audit.A1739

set_option autoImplicit false

namespace Sub.S1739h2

theorem solution : ¬ Audit.A1739.claim_2 := by
  intro h
  have hf : Audit.A1739.fourPiece [0, 1, 2, 3] := by
    refine ⟨by decide, rfl, by simp, ?_, by decide, by decide⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  have hc := h [0, 1, 2, 3] hf
  have hne : Audit.A1739.spanningCount [0, 1, 2, 3]
      (Audit.A1739.inducedEdges [0, 1, 2, 3] (Audit.A1739.wheelEdges 5 2)) ≠ 32 := by
    decide
  exact hne hc

end Sub.S1739h2
