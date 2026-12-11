import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace Audit.A2386

def claim_1 : Prop :=
  ∀ (n : Nat) (c d : Int), 3 < n →
    ((¬ n.Prime) ∨ (n.Prime ∧ ∀ x : Int, x^2 % (n:Int) ≠ d % (n:Int))) →
    (Matrix.det (fun i j : Fin n =>
      ((i.val : Int)^2 + c*(i.val:Int)*(j.val:Int) + d*(j.val:Int)^2)^(n-2))) %
        ((n:Int)^2) = 0

end Audit.A2386
