import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A2394

def pencil (x s t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x,1,-s,0; 1,x,0,-t; -1,0,x-(s-1),-t; 0,-1,-s,x-(t-1)]

def printedPolynomial (x s t : ℝ) : ℝ :=
  x^4+(-s-t+2)*x^3+(-2*s-2*t)*x^2+(2*s*t-2)*x+3*s*t+s+t-1

def claim_1 : Prop :=
  ∀ (x : ℝ) (n s t : ℕ), 7 ≤ n → 1 ≤ s → s ≤ t → s+t+2 = n →
    (pencil x s t).det = printedPolynomial x s t

def claim_2 : Prop :=
  (∀ (x : ℝ) (n : ℕ), 7 ≤ n →
    printedPolynomial x 1 ((n:ℝ)-3) = (x^2-2)*(6-2*n+(4-(n:ℝ))*x+x^2)) ∧
   (∀ (x : ℝ) (n s t : ℕ), 7 ≤ n → 1 ≤ s → s ≤ t → s+t+2=n →
    printedPolynomial x ((s:ℝ)-1) ((t:ℝ)+1) - printedPolynomial x s t =
      (2*x+3)*((s:ℝ)-t-1)) ∧
   (∀ (x : ℝ) (n s t : ℕ), 7 ≤ n → 1 ≤ s → s ≤ t → s+t+2=n → 0 ≤ x →
    printedPolynomial x ((s:ℝ)-1) ((t:ℝ)+1) < printedPolynomial x s t)

end Audit.A2394
