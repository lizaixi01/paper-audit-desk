import Mathlib
import Audit.A4499
import Audit.A4499s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4671

theorem solution : Audit.A4499.claim_1 ↔ Audit.A4499s1.claim_1 := by
  unfold Audit.A4499.claim_1 Audit.A4499s1.claim_1
  refine forall_congr' fun n => forall_congr' fun v => ?_
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => v i * star (v j))
  have h : (∏ i, (Complex.normSq (v i) : ℂ)) = ∏ i, (↑(‖v i‖ ^ 2) : ℂ) := by
    simp only [Complex.normSq_eq_norm_sq]
  exact iff_of_eq (congrArg₂ (fun x y : ℂ => x = (n.factorial : ℂ) * y)
    (Matrix.permanent_transpose M).symm h)

end Sub.S4671
