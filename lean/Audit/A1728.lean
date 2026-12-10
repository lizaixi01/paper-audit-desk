import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

set_option autoImplicit false

namespace Audit.A1728

def matrixSwapDifference {d : Nat} (a : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  a - a.submatrix (Equiv.swap i j) (Equiv.swap i j)

def claim_1 : Prop :=
  ∀ d : Nat, ∀ a : Matrix (Fin d) (Fin d) ℝ, ∀ i j : Fin d,
    a.IsSymm → i ≠ j →
    (matrixSwapDifference a i j).rank = 2 ∧ (matrixSwapDifference a i j).trace = 0

end Audit.A1728
