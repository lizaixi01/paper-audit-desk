import Mathlib
import Audit.A3500
import Audit.A3500s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s12

open Audit.A3500s12

private theorem quad (x : Fin 2 → ℝ) :
    (∑ i, ∑ j, x i * mstar i j * x j) =
      2/3 * (x 0)^2 + 2 * (-(1/3)) * x 0 * x 1 + 1/6 * (x 1)^2 := by
  simp [Fin.sum_univ_two,mstar]
  ring

theorem solution : Audit.A3500.claim_12 ↔ Audit.A3500s12.claim_1 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x
      rw [quad]
      exact h _ _
  · intro h x y
    have q := h.2 ![x,y]
    rw [quad] at q
    exact q

end Sub.S3500s12
