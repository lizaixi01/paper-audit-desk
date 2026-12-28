import Mathlib
import Audit.A10234
import Audit.A10234s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s1

open Audit.A10234 Audit.A10234s1 MeasureTheory

private theorem sameI (d : ℕ) (a : ℝ) (x : Vec d) (e : ℝ) :
    principalIntegral d a x e = ∫ t in shell d e, sing a x t := by
  unfold principalIntegral shell sing diffCos
  simp only [one_div, real_inner_comm]
  <;> rfl

theorem solution : Audit.A10234.claim_1 ↔ Audit.A10234s1.claim_1 := by
  unfold Audit.A10234.claim_1 Audit.A10234s1.claim_1
  simp only [sameI]
  <;> rfl

end Sub.S10234s1
