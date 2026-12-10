import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1738

open scoped BigOperators

def lapDegree {n : Nat} (adj : Fin n → Fin n → Bool) (i : Fin n) : Nat :=
  ((List.finRange n).filter (adj i)).length

noncomputable def adjacencyMatrix {n : Nat} (adj : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if adj i j then 1 else 0

noncomputable def degreeMatrix {n : Nat} (adj : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => (lapDegree adj i : ℝ))

noncomputable def normalizedLaplacian {n : Nat} (adj : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else
    -adjacencyMatrix adj i j / (Real.sqrt (lapDegree adj i) * Real.sqrt (lapDegree adj j))

def claim_1 : Prop :=
  ∀ n : Nat, ∀ adj : Fin n → Fin n → Bool, ∀ lambda : ℝ,
    (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → (∀ i, 0 < lapDegree adj i) →
    (adjacencyMatrix adj + (-lambda - 1) • degreeMatrix adj).det =
      (∏ i, (lapDegree adj i : ℝ)) * (normalizedLaplacian adj - lambda • 1).det

end Audit.A1738
