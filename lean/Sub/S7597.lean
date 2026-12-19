import Audit.A4985
import Audit.A4985s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7597

open Audit.A4985

theorem solution : Audit.A4985.claim_23 ↔ Audit.A4985s23.claim_1 := by
  have ord : ∀ i : Fin 9, (Audit.A4985s23.below 0 i ∧ Audit.A4985s23.below i 3) ↔ (⟨i⟩ : D13) ≤ r13 := by
    unfold Audit.A4985s23.below
    decide +kernel
  have lab : ∀ i : Fin 9, i ∈ ([0,1,2,3] : List (Fin 9)) ↔ labels13 i = true := by
    decide +kernel
  constructor
  · intro h i
    exact (ord i).trans ((h ⟨i⟩).symm.trans (lab i).symm)
  · intro h x
    exact (lab x.id).symm.trans ((h x.id).symm.trans (ord x.id))

end Sub.S7597
