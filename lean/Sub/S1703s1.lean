import Mathlib
import Audit.A1703
import Audit.A1703s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1703s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1703.claim_1 ↔ Audit.A1703s1.claim_1 := by
  have agree {α : Type} (xs : List α) : Audit.A1703.aimSubsets xs = Audit.A1703s1.subsets xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [Audit.A1703.aimSubsets, Audit.A1703s1.subsets, ih]
  unfold Audit.A1703.claim_1 Audit.A1703s1.claim_1
  simp only [Audit.A1703.aimBest,Audit.A1703s1.maximum,agree]
  rfl

end Sub.S1703s1
