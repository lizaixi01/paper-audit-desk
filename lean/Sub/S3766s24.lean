import Mathlib
import Audit.A3766
import Audit.A3766s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3766s24

open scoped BigOperators

theorem solution : Audit.A3766.claim_24 ↔ Audit.A3766s24.claim_1 := by
  unfold Audit.A3766.claim_24 Audit.A3766s24.claim_1
  have eq (l : ℝ) (n : ℕ) : Audit.A3766.laplaceIndependentSum l n = Audit.A3766s24.sumLaw l n := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n h0 h1 => rw [Audit.A3766.laplaceIndependentSum, Audit.A3766s24.sumLaw, h1]; rfl
  simp only [eq]

end Sub.S3766s24
