import Mathlib
import Audit.A2892
import Audit.A2892s101

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s101

set_option maxHeartbeats 100000 in
theorem combine_eq (terms : List (ℤ × List ℤ)) :
    Audit.A2892.mLin terms = Audit.A2892s101.linearCombo terms := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    change List.zipWith (fun x y => t.1 * x + y) t.2 (Audit.A2892.mLin ts) =
      List.zipWith (fun x y => t.1 * x + y) t.2 (Audit.A2892s101.linearCombo ts)
    rw [ih]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_101 ↔ Audit.A2892s101.claim_1 := by
  unfold Audit.A2892.claim_101 Audit.A2892s101.claim_1
  simp only [combine_eq] <;> rfl

end Sub.S2892s101
