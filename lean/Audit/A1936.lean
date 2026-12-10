import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1936

def pencil (x s t : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![x,1,-s,0; 1,x,0,-t; -1,0,x-(s-1),-t; 0,-1,-s,x-(t-1)]

def printedPolynomial (x s t : ℚ) : ℚ :=
  x^4+(-s-t+2)*x^3+(-2*s-2*t)*x^2+(2*s*t-2)*x+3*s*t+s+t-1

def claim_1 : Prop :=
  ∀ x s t : ℚ, (pencil x s t).det = printedPolynomial x s t

def claim_2 : Prop :=
  (∀ x n : ℚ, printedPolynomial x 1 (n-3) = (x^2-2)*(6-2*n+(4-n)*x+x^2)) ∧
  (∀ x s t : ℚ, printedPolynomial x (s-1) (t+1) - printedPolynomial x s t =
    (2*x+3)*(s-t-1)) ∧
  (∀ x s t : ℚ, 0 ≤ x → s ≤ t →
    printedPolynomial x (s-1) (t+1) < printedPolynomial x s t)

end Audit.A1936
