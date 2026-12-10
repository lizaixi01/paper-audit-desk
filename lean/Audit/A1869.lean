import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1869

def claim_1 : Prop :=
  ∀ (m n : Nat) (R : Type) [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (W : Matrix (Fin n) (Fin n) R)
    (U V : Matrix (Fin m) (Fin n) R), IsUnit A.det → IsUnit W.det →
      (A+U*W*V.transpose).det = A.det*W.det*(W⁻¹+V.transpose*A⁻¹*U).det

def claim_2 : Prop :=
  ∀ (m n : Nat) (R : Type) [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (U V : Matrix (Fin m) (Fin n) R),
    IsUnit A.det →
    (A+U*V.transpose).det = A.det*(1+V.transpose*A⁻¹*U).det ∧
    (1+U*V.transpose).det = (1+V.transpose*U).det

abbrev FourVariables := MvPolynomial (Fin 4) ℚ

noncomputable def determinantTwo : FourVariables :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

noncomputable def cayleyOperator (f : FourVariables) : FourVariables :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 3 f) -
  MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)

def claim_3 : Prop :=
  ∀ s : Nat, 0 < s →
    cayleyOperator (determinantTwo^s) =
      (s : FourVariables)*((s : FourVariables)+1)*determinantTwo^(s-1)

end Audit.A1869
