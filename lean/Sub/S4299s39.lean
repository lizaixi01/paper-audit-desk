import Mathlib
import Audit.A4299
import Audit.A4299s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4299s39

open SimpleGraph Matrix
open scoped BigOperators

private theorem row_agrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k l : ℕ) (u : V) :
    Audit.A4299.rowC G k l u = ∑ v : V, Audit.A4299s39.shiftedSquare G k l u v := by
  unfold Audit.A4299.rowC Audit.A4299.matC Audit.A4299.coeffA Audit.A4299.coeffB
    Audit.A4299s39.shiftedSquare Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_one]

private theorem terms_agree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k l : ℕ) (u : V) :
    (∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - k - 1)) -
      ((Fintype.card V : ℝ) - 1 - G.degree u) * l =
    (∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (k + 1 : ℝ))) -
      (Fintype.card V - (G.degree u : ℝ) - 1) * l := by
  have hsum : (∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - k - 1)) =
      ∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (k + 1 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro v _
    exact (sub_add_eq_sub_sub ..).symm
  rw [hsum,sub_right_comm (Fintype.card V : ℝ) 1 _]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4299.claim_39 ↔ Audit.A4299s39.claim_1 := by
  unfold Audit.A4299.claim_39 Audit.A4299s39.claim_1
  constructor
  · intro first V _ _ _ G _ u k l
    rw [← row_agrees,← terms_agree]
    exact first V G k l u
  · intro second V _ _ _ G _ k l u
    rw [row_agrees,terms_agree]
    exact second V G u k l

end Sub.S4299s39
