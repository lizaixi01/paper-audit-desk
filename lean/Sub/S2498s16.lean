import Mathlib
import Audit.A2498
import Audit.A2498s16

set_option autoImplicit false

namespace Sub.S2498s16

theorem solution : Audit.A2498.claim_16 ↔ Audit.A2498s16.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2498.refute_claim_16
  · intro h
    exfalso
    unfold Audit.A2498s16.claim_1 at h
    obtain ⟨_, _, _, _, h5, _, h9⟩ := h
    unfold Audit.A2498s16.HasWeightCount at h5 h9
    have e5 := h5.2
    have e9 := h9.2
    omega

end Sub.S2498s16
