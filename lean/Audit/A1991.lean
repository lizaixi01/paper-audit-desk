import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Audit.A1991

def walkMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ((A^j.val).mulVec z) i

def claim_1 : Prop := ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℝ), (∃ U, walkMatrix n A z * U=1) →
    P*A=A*P → P.mulVec z=z → P=1

end Audit.A1991
