import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s29

noncomputable def matPolySum (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℂ) :=
  fun a b => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i a b)

noncomputable def matPolyX (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℂ) :=
  fun a b => (if a = b then MvPolynomial.C x else 0) +
    ∑ i, MvPolynomial.X i * MvPolynomial.C (A i a b)

noncomputable def mixedDiscriminant (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ))
    ((List.finRange d).foldl
      (fun p i => MvPolynomial.pderiv i p)
      (Matrix.det (matPolySum d A)))

noncomputable def mixedCharacteristicPolynomialValue (d : ℕ)
    (A : Fin d → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ))
    ((List.finRange d).foldl
      (fun p i => p - MvPolynomial.pderiv i p)
      (Matrix.det (matPolyX d A x)))

noncomputable def mixedCharacteristicPolynomialConstantCoefficient (d : ℕ)
    (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  mixedCharacteristicPolynomialValue d A 0

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    mixedCharacteristicPolynomialConstantCoefficient d A =
        mixedDiscriminant d A ∧
      mixedDiscriminant d A =
        MvPolynomial.eval (fun _ => (0 : ℂ))
          ((List.finRange d).foldl
            (fun p i => MvPolynomial.pderiv i p)
            (Matrix.det (matPolySum d A)))

end Audit.A2568s29
