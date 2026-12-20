import Mathlib
import Audit.A2504
import Audit.A2504s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2504s25

open scoped BigOperators

theorem solution : Audit.A2504.claim_25 ↔ Audit.A2504s25.claim_1 := by
  unfold Audit.A2504.claim_25 Audit.A2504s25.claim_1 Audit.A2504.isDualPolyCode
  let C := Audit.A2504.polyToVecCode 3 9 (Audit.A2504.dcSpan2 3 9 (Polynomial.X^2+Polynomial.X+1) 0 (Polynomial.X+1) (Polynomial.X^6+Polynomial.X^3+1))
  let D := Audit.A2504.polyToVecCode 3 9 (Audit.A2504.dcSpan1 3 9 (Polynomial.X^2-1) (Polynomial.X-1))
  change D = Audit.A2504.dcDual C ↔ ∀ w, w ∈ D ↔ ∀ z ∈ C, Audit.A2504.dcDot z w = 0
  constructor
  · intro h w
    rw [h]
    rfl
  · intro h
    apply Submodule.ext
    intro w
    exact h w

end Sub.S2504s25
