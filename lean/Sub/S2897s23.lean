import Mathlib
import Audit.A2897
import Audit.A2897s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2897s23

open scoped BigOperators

theorem solution : Audit.A2897.claim_23 ↔ Audit.A2897s23.claim_1 := by
  unfold Audit.A2897.claim_23 Audit.A2897s23.claim_1
  constructor
  · intro h n A Am dy hA hdy hAm
    have hAq : ((n:ℚ)-1)*((n:ℚ)-2) ≤ 2*(A:ℚ) := by linarith only [hA]
    have hdyq : 2*(dy:ℚ) ≤ (n:ℚ)-2 := by linarith only [hdy]
    have hAi : (n-1)*(n-2) ≤ 2*A := by exact_mod_cast hAq
    have hdyi : 2*dy ≤ n-2 := by exact_mod_cast hdyq
    have hgoal := h hAi hdyi hAm
    have hcast : ((n:ℚ)-1)*((n:ℚ)-3) < 2*(Am:ℚ) := by exact_mod_cast hgoal
    linarith only [hcast]
  · intro h n A Am dy hA hdy hAm
    have hAq : ((n:ℚ)-1)*((n:ℚ)-2) ≤ 2*(A:ℚ) := by exact_mod_cast hA
    have hdyq : 2*(dy:ℚ) ≤ (n:ℚ)-2 := by exact_mod_cast hdy
    have ht := h n A Am dy (by linarith only [hAq]) (by linarith only [hdyq]) hAm
    have hcast : ((n:ℚ)-1)*((n:ℚ)-3) < 2*(Am:ℚ) := by linarith only [ht]
    exact_mod_cast hcast

end Sub.S2897s23
