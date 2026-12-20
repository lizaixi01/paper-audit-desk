import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s48

open scoped BigOperators

def tensorMatrix {l m p q : Type} (A : Matrix l m ℂ) (B : Matrix p q ℂ) :
    Matrix (l × p) (m × q) ℂ :=
  Matrix.of (fun i j => A i.1 j.1 * B i.2 j.2)
def claim_1 : Prop :=
  ∀ (l m n p q r : Type) [Fintype m] [Fintype q]
    (A : Matrix l m ℂ) (B : Matrix p q ℂ) (D : Matrix m n ℂ) (F : Matrix q r ℂ),
    tensorMatrix A B * tensorMatrix D F = tensorMatrix (A*D) (B*F)

end Audit.A3636s48
