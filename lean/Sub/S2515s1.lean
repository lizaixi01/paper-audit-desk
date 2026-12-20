import Mathlib
import Audit.A2515
import Audit.A2515s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2515s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2515.claim_1 ↔ Audit.A2515s1.claim_1 := by
  have hp (k n : ℕ) : Audit.A2515.parts k n=Audit.A2515s1.reciprocalSum k n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => simp only [Audit.A2515.parts,Audit.A2515s1.reciprocalSum,ih]
  have hc (u : ℂ) (N n : ℕ) : Audit.A2515.rawProduct u N n=Audit.A2515s1.egfCoeff u N n := by
    induction N generalizing n with
    | zero => rfl
    | succ N ih => simp only [Audit.A2515.rawProduct,Audit.A2515s1.egfCoeff,ih]; rfl
  unfold Audit.A2515.claim_1 Audit.A2515s1.claim_1
  simp only [Audit.A2515.orderH,Audit.A2515s1.orderH,Audit.A2515.rhsH,Audit.A2515.weighted,Audit.A2515s1.weighted,hp,hc]
  rfl

end Sub.S2515s1
