import Mathlib
import Audit.A10219
import Audit.A10219s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s46

open Audit.A10219 Audit.A10219s46

variable {n : ℕ}

private theorem pairing_trace (X : RMat n n) (i j : Fin n) :
    matrixInner n (canonicalMatrix n i j) X = pairing (unitEntry i j) X := by
  unfold matrixInner Matrix.trace pairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  simp [Matrix.transpose_apply, canonicalMatrix, unitEntry, ite_and]

private theorem general (M X : RMat n n) (S : Edges n n) :
    generalFeasible n M X S ↔
    ∀ i j, (i,j) ∈ S → pairing (unitEntry i j) X = pairing (unitEntry i j) M := by
  simp [generalFeasible, Prod.forall, pairing_trace]

private theorem entries (M X : RMat n n) (S : Edges n n) :
    entryFeasible n M X S ↔ agrees S X M := by
  simp [entryFeasible, Prod.forall, agrees]

private theorem zero_general (M X : RMat n n) (S : Edges n n) :
    generalRankMinimizer n (X - M) S 0 ↔ generalFeasible n M X S := by
  unfold generalRankMinimizer
  have h (A : RMat n n) : pairing A (X - M) = pairing A X - pairing A M := by
    simp only [pairing, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have z (A : RMat n n) : pairing A 0 = 0 := by simp [pairing]
  simp only [general, h, z, eq_comm (a := (0 : ℝ)), sub_eq_zero, Matrix.rank_zero,
    Nat.zero_le, implies_true, and_true]

private theorem zero_entry (M X : RMat n n) (S : Edges n n) :
    entryRankMinimizer n (X - M) S 0 ↔ entryFeasible n M X S := by
  simp [entryRankMinimizer, entryFeasible, eq_comm (a := (0 : ℝ)), sub_eq_zero]

theorem solution : Audit.A10219.claim_46 ↔ Audit.A10219s46.claim_1 := by
  constructor
  · intro h n M S X
    have t (Y : RMat n n) : generalFeasible n M Y S ↔ entryFeasible n M Y S :=
      (general M Y S).trans ((h n M Y S).trans (entries M Y S).symm)
    simp only [generalRankMinimizer, entryRankMinimizer, t]
  · intro h n M X S
    exact (general M X S).symm.trans <| (zero_general M X S).symm.trans <|
      (h n (X - M) S 0).trans <| (zero_entry M X S).trans (entries M X S)

end Sub.S10219s46
