import Mathlib
import Audit.A4985
import Audit.A4985s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4985s27

set_option maxHeartbeats 100000 in
theorem label27 (i : Fin 10) :
    Audit.A4985.labels21 i = true ↔ i ∈ Audit.A4985s27.labels := by
  fin_cases i <;> norm_num [Audit.A4985.labels21, Audit.A4985s27.labels]

set_option maxHeartbeats 100000 in
theorem lower27 (i : Fin 10) :
    (⟨i⟩ : Audit.A4985.D21) ≤ Audit.A4985.r21 ↔
      Audit.A4985s27.below 0 i ∧ Audit.A4985s27.below i 4 := by
  change (Audit.A4985.fig21.le i 4 = true) ↔ _
  fin_cases i <;> norm_num [Audit.A4985.fig21, Audit.A4985s27.below, Nat.testBit]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4985.claim_27 ↔ Audit.A4985s27.claim_1 := by
  unfold Audit.A4985.claim_27 Audit.A4985.filled Audit.A4985s27.claim_1
  constructor
  · intro h i
    exact (label27 i).symm.trans ((h ⟨i⟩).trans (lower27 i))
  · intro h x
    cases x with
    | mk i => exact (label27 i).trans ((h i).trans (lower27 i).symm)

end Sub.S4985s27
