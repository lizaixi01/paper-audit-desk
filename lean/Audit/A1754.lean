import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace Audit.A1754

noncomputable def symmetricOffDiagonal {n : Nat} (m : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 m m.transpose 0

def claim_1 : Prop :=
  ∀ n : Nat, ∀ m : Matrix (Fin n) (Fin n) ℝ,
    (symmetricOffDiagonal m).charpoly = (m.transpose * m).charpoly.comp (Polynomial.X^2)

end Audit.A1754
