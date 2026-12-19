import Mathlib
import Audit.A3313
import Audit.A3313s77

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3313s77

private theorem complete_matrix_agrees (n : ℕ) :
    Audit.A3313.sgK n = Audit.A3313s77.completeAdjacency n := by
  ext i j
  rw [Audit.A3313s77.completeAdjacency, SimpleGraph.adjMatrix_apply]
  change (if i = j then (0 : ℝ) else 1) = if i ≠ j then 1 else 0
  by_cases h : i = j
  · rw [if_pos h, if_neg (fun hne => hne h)]
  · rw [if_neg h, if_pos h]

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3313.claim_77 ↔ Audit.A3313s77.claim_1 := by
  unfold Audit.A3313.claim_77 Audit.A3313s77.claim_1 Audit.A3313.sgSpec
  constructor
  · intro first n hn
    rw [← complete_matrix_agrees, ← Multiset.singleton_add, add_comm]
    exact first n hn
  · intro second n hn
    rw [complete_matrix_agrees, add_comm, Multiset.singleton_add]
    exact second n hn

end Sub.S3313s77
