import Mathlib
import Audit.A1682

set_option autoImplicit false

namespace Sub.S2197

theorem solution : Audit.A1682.claim_1 := by
  intro n _ X _ S hctrl σ hS
  have hrow : ∀ (k : ℕ) (i : Fin n),
      Matrix.mulVec ((X.adjMatrix ℝ) ^ k) (Audit.A1682.charVec S) (σ i) =
      Matrix.mulVec ((X.adjMatrix ℝ) ^ k) (Audit.A1682.charVec S) i := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [Audit.A1682.charVec, hS i]
    | succ k ih =>
      intro i
      calc
        Matrix.mulVec ((X.adjMatrix ℝ) ^ (k + 1)) (Audit.A1682.charVec S) (σ i)
          = Matrix.mulVec (X.adjMatrix ℝ)
              (Matrix.mulVec ((X.adjMatrix ℝ) ^ k) (Audit.A1682.charVec S)) (σ i) := by
            rw [pow_succ', Matrix.mulVec_mulVec]
        _ = ∑ j : Fin n, (X.adjMatrix ℝ) (σ i) j *
              Matrix.mulVec ((X.adjMatrix ℝ) ^ k) (Audit.A1682.charVec S) j := rfl
        _ = ∑ j : Fin n, (X.adjMatrix ℝ) (σ i) (σ j) *
              Matrix.mulVec ((X.adjMatrix ℝ) ^ k) (Audit.A1682.charVec S) (σ j) := by
            exact (Fintype.sum_equiv σ.toEquiv _ _ fun j => rfl).symm
        _ = ∑ j : Fin n, (X.adjMatrix ℝ) i j *
              Matrix.mulVec ((X.adjMatrix ℝ) ^ k) (Audit.A1682.charVec S) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ih j]
            simp [SimpleGraph.adjMatrix_apply, σ.map_rel_iff]
        _ = Matrix.mulVec ((X.adjMatrix ℝ) ^ (k + 1)) (Audit.A1682.charVec S) i := by
            symm
            rw [pow_succ', ← Matrix.mulVec_mulVec]
            rfl
  intro v
  by_contra hne
  apply hctrl
  apply Matrix.det_zero_of_row_eq hne
  ext j
  exact hrow (Fintype.equivFin (Fin n) j).val v

end Sub.S2197
