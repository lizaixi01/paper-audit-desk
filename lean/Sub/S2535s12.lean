import Mathlib
import Audit.A2535
import Audit.A2535s12

set_option autoImplicit false

namespace Sub.S2535s12

theorem solution : Audit.A2535.claim_12 ↔ Audit.A2535s12.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2535s12.claim_1
    refine ⟨⟨_, rfl, ?_, ?_, ?_, ?_, ⟨_, rfl⟩⟩, ⟨_, rfl, ?_, ?_, ?_, ?_, ⟨_, rfl⟩⟩, ⟨_, rfl, ?_, ?_, ?_, ?_, ⟨_, rfl⟩⟩, ⟨_, rfl, ?_, ?_, ?_, ?_, ⟨_, rfl⟩⟩, ⟨_, rfl, ?_, ?_, ?_, ?_, ⟨_, rfl⟩⟩⟩
    all_goals refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    all_goals norm_num
  · intro _
    exact Audit.A2535.prove_claim_12

end Sub.S2535s12
