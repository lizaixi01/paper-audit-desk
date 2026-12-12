import Mathlib
import Audit.A2541
import Audit.A2541s11

set_option autoImplicit false

namespace Sub.S2541s11

theorem solution : Audit.A2541.claim_11 ↔ Audit.A2541s11.claim_1 := by
  constructor
  · intro _
    intro V ι cubes cdcl _ _ hsound _ _
    constructor
    · exact Iff.rfl
    · intro href
      show ∀ a, ∃ i, Audit.A2541s11.cubeHolds a (cubes i)
      intro a
      exact Classical.byContradiction (fun hnot => hsound _ href ⟨a, hnot⟩)
  · intro _
    exact Audit.A2541.prove_claim_11

end Sub.S2541s11
