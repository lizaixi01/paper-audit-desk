import Audit.A4402
import Audit.A4402s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5265

open Audit.A4402s9

noncomputable def matrix9 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1

noncomputable def coords9 (u : Triple) : Fin 3 → ℝ := ![u.1, u.2.1, u.2.2]

theorem changeBasis9 (u v : Triple) :
    dotProduct (coords9 u) (matrix9.mulVec (coords9 v)) = meetNum u v := by
  simp [dotProduct, coords9, matrix9, Matrix.mulVec, Fin.sum_univ_three, meetNum]

theorem compare9 (r t : ℝ) :
    dotProduct (fun _ : Fin 3 => (1:ℝ)) (matrix9.mulVec ![9 - 9 * r, 3, 0]) -
      t * dotProduct (fun _ : Fin 3 => (1:ℝ)) (matrix9.mulVec (fun _ => 1)) =
    gEdge 0 r t := by
  have c : (fun _ : Fin 3 => (1:ℝ)) = coords9 curveClass := by
    funext i
    fin_cases i <;> rfl
  have d : (![9 - 9 * r, 3, 0] : Fin 3 → ℝ) = coords9 (restrictionClass 0 r) := by
    simp [coords9, restrictionClass]
  rw [c, d, changeBasis9, changeBasis9]
  rfl

theorem solution : Audit.A4402.claim_9 ↔ Audit.A4402s9.claim_1 := by
  constructor
  · intro h r t
    exact (compare9 r t).symm.trans (h r t)
  · intro h r t
    exact (compare9 r t).trans (h r t)

end Sub.S5265
