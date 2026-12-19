import Mathlib
import Audit.A1757

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8059

open Audit.A1757

theorem prove_claim_1 : Audit.A1757.claim_1 := by
  intro p x _ _ _ _
  have eq : expandedGain p x =
      (Real.sqrt 2/4)*(p+x-(2-Real.sqrt 2))^2+(2-Real.sqrt 2) := by
    unfold expandedGain
    linear_combination (1-(p+x)/2-Real.sqrt 2/4) * Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  refine ⟨eq,?_⟩
  rw [eq]
  exact le_add_of_nonneg_left (by positivity)

end Sub.S8059
