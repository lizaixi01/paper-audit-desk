import Mathlib
import Audit.A3410
import Audit.A3410s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3410s2

open MeasureTheory Audit.A3410 Audit.A3410s2

theorem sq6 (x : EuclideanSpace ℝ (Fin 6)) :
    ‖x‖ ^ 4 = (sqNorm6 x.ofLp) ^ 2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, EuclideanSpace.norm_sq_eq]
  simp [sqNorm6, Fin.sum_univ_succ, Real.norm_eq_abs]
  ring

theorem integrals (z : ℂ) : f2Graphical 2 z = f2_two z := by
  have h1 : (vecE1 6).ofLp = e1six := by
    funext i
    fin_cases i <;> rfl
  have hz : (vecEmb 6 z).ofLp = complexVec6 z := by
    funext i
    fin_cases i <;> rfl
  unfold f2Graphical f2_two
  congr 1
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).integral_comp'
    (fun y => 1 / (sqNorm6 y ^ 2 * sqDist6 y e1six ^ 2 * sqDist6 y (complexVec6 z) ^ 2))]
  apply integral_congr_ae
  filter_upwards with x
  change 1 / (‖x‖ ^ 4 * ‖x - vecE1 6‖ ^ 4 * ‖x - vecEmb 6 z‖ ^ 4) =
    1 / (sqNorm6 x.ofLp ^ 2 * sqDist6 x.ofLp e1six ^ 2 * sqDist6 x.ofLp (complexVec6 z) ^ 2)
  rw [sq6, sq6, sq6, ← h1, ← hz]
  rfl

theorem solution : Audit.A3410.claim_2 ↔ Audit.A3410s2.claim_1 := by
  simp only [Audit.A3410.claim_2, Audit.A3410s2.claim_1, integrals]

end Sub.S3410s2
