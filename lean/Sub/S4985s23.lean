import Mathlib
import Audit.A4985
import Audit.A4985s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4985s23

set_option maxHeartbeats 100000 in
theorem label23 (i : Fin 9) :
    Audit.A4985.labels13 i = true ↔ i ∈ ([0,1,2,3] : List (Fin 9)) := by
  fin_cases i <;> norm_num [Audit.A4985.labels13]

set_option maxHeartbeats 100000 in
theorem lower23 (i : Fin 9) :
    (⟨i⟩ : Audit.A4985.D13) ≤ Audit.A4985.r13 ↔
      Audit.A4985s23.below 0 i ∧ Audit.A4985s23.below i 3 := by
  change (Audit.A4985.fig13.le i 3 = true) ↔ _
  fin_cases i <;> norm_num [Audit.A4985.fig13, Audit.A4985s23.below, Nat.testBit]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4985.claim_23 ↔ Audit.A4985s23.claim_1 := by
  unfold Audit.A4985.claim_23 Audit.A4985.filled Audit.A4985s23.claim_1
  constructor
  · intro h i
    exact (lower23 i).symm.trans ((h ⟨i⟩).symm.trans (label23 i))
  · intro h x
    cases x with
    | mk i => exact (label23 i).trans ((h i).symm.trans (lower23 i).symm)

end Sub.S4985s23
