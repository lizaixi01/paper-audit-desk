import Mathlib
import Audit.A2535
import Audit.A2535s11

set_option autoImplicit false

namespace Sub.S2535s11

theorem solution : Audit.A2535.claim_11 ↔ Audit.A2535s11.claim_1 := by
  constructor
  · intro _
    intro Var cubes solver _
    refine ⟨Iff.rfl, ?_, ?_⟩
    · intro h a
      exact Classical.byContradiction (fun ha => h ⟨a, ha⟩)
    · intro hcan a
      exact Classical.byContradiction (fun ha => solver.sound cubes hcan ⟨a, ha⟩)
  · intro _
    exact Audit.A2535.prove_claim_11

end Sub.S2535s11
