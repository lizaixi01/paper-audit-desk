import Mathlib
import Audit.A2000

set_option autoImplicit false

namespace Sub.S2000h1

theorem solution : ¬ Audit.A2000.claim_1 := by
  intro h
  have hI : Audit.A2000.countI = 1 := rfl
  have hJ : Audit.A2000.countJ = 2 := rfl
  have hF : Audit.A2000.factor = (1 : ℚ) / 2 := by
    norm_num [Audit.A2000.factor, Audit.A2000.binaryCode]
  unfold Audit.A2000.claim_1 at h
  rw [hI, hJ, hF] at h
  norm_num at h

end Sub.S2000h1
