import Audit.A5510
import Audit.A5510s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8589

open Audit.A5510 Audit.A5510s22

private theorem expProfileEq (n : ℕ) : ex52_u n = profile n := by
  funext x
  by_cases h : -(n : ℝ) ≤ x ∧ x ≤ 0
  · simp only [ex52_u, profile, Set.mem_Icc, ite_eq_left h]
  · simp only [ex52_u, profile, Set.mem_Icc, ite_eq_right h]

theorem solution : Audit.A5510.claim_22 ↔ Audit.A5510s22.claim_1 := by
  unfold Audit.A5510.claim_22 Audit.A5510s22.claim_1
  simp only [expProfileEq, conv52_supDist]

end Sub.S8589
