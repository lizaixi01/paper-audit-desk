import Mathlib
import Audit.A1892

set_option autoImplicit false

namespace Sub.S1892h5

theorem solution : ¬ Audit.A1892.claim_5 := by
  intro h
  have h2 := h 2 3 (by norm_num) (by norm_num) (by norm_num)
  have hl : Audit.A1892.edgeProduct 3 (Audit.A1892.pathEdge 2) = 64 := by decide
  have hr : (3 - 1) ^ (3 - 1) * ((Audit.A1892.shortFactors 2 3).map (fun i => i ^ (2 * i))).prod = 4 := by decide
  rw [hl, hr] at h2
  norm_num at h2

end Sub.S1892h5
