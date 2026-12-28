import Mathlib
import Audit.A10234
import Audit.A10234s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s23

open Audit.A10234 Audit.A10234s23

private theorem meanIdentity {n : ℕ} (a : Tab n) :
    mean2 a = totalMean a := by
  unfold totalMean mean2 avg
  rw [← Finset.sum_div,div_div,sq]

private theorem dcIdentity {n : ℕ} (a : Tab n) :
    dc a = doubleCenter a := by
  funext i j
  unfold dc doubleCenter
  rw [meanIdentity]
  rfl

private theorem normIdentity {p n : ℕ} (X : Fin n → Fin p → ℝ) :
    distTab (fun i => (WithLp.toLp 2 (X i) : Vec p)) = distanceMatrix X := by
  funext i j
  unfold distTab distanceMatrix euclideanDistance euclideanNorm
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq,sq_abs]
  <;> rfl

private theorem normalize (u v : ℝ) : 1 / v * u = u / v := by
  rw [one_div, div_eq_mul_inv, mul_comm]

private theorem identify {n p q : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) :
    (emp (distanceMatrix X) (distanceMatrix Y) =
      firstS (distanceMatrix X) (distanceMatrix Y) + secondS (distanceMatrix X) (distanceMatrix Y) -
        2 * thirdS (distanceMatrix X) (distanceMatrix Y)) ↔
    (vnSq X Y = s1 X Y + s2 X Y - 2 * s3 X Y) := by
  unfold emp firstS secondS thirdS rawProd vnSq s1 s2 s3
  simp only [meanIdentity,dcIdentity,totalMean,normalize]

theorem solution : Audit.A10234.claim_23 ↔ Audit.A10234s23.claim_1 := by
  constructor
  · intro h p q n hp hq hn X Y
    apply (identify X Y).mp
    have h' := h p q n hp hq hn
      (fun i => WithLp.toLp 2 (X i)) (fun j => WithLp.toLp 2 (Y j))
    simpa only [normIdentity] using h'
  · intro h p q n hp hq hn X Y
    let A := fun i => (X i).ofLp
    let B := fun j => (Y j).ofLp
    have h' := (identify A B).mpr (h p q n hp hq hn A B)
    rw [← normIdentity, ← normIdentity] at h'
    exact h'

end Sub.S10234s23
