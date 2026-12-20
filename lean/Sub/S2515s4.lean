import Mathlib
import Audit.A2515
import Audit.A2515s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2515s4

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2515.claim_4 ↔ Audit.A2515s4.claim_1 := by
  have hp (k n : ℕ) : Audit.A2515.parts k n=Audit.A2515s4.reciprocalSum k n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => simp only [Audit.A2515.parts,Audit.A2515s4.reciprocalSum,ih]
  unfold Audit.A2515.claim_4 Audit.A2515s4.claim_1
  simp only [Audit.A2515.weighted,Audit.A2515s4.weighted,hp]
  rfl

end Sub.S2515s4
