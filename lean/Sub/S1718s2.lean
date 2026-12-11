import Mathlib
import Audit.A1718
import Audit.A1718s2

set_option autoImplicit false

namespace Sub.S1718s2

theorem solution : Audit.A1718.claim_2 ↔ Audit.A1718s2.claim_1 := by
  constructor
  · intro h
    unfold Audit.A1718.claim_2 at h
    norm_num at h
  · intro h
    unfold Audit.A1718s2.claim_1 at h
    obtain ⟨-, -, -, -, h5, -⟩ := h
    unfold Audit.A1718s2.c12453 Audit.A1718s2.CL12453 Audit.A1718s2.CD12453 at h5
    norm_num [Audit.A1718s2.c12453, Audit.A1718s2.CL12453, Audit.A1718s2.CD12453] at h5

end Sub.S1718s2
