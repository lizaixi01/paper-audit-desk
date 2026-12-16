import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s29

noncomputable def detSumZ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  Matrix.det (fun a b => ∑ i : Fin d, MvPolynomial.C (A i a b) * MvPolynomial.X i)

noncomputable def detSumZX (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : MvPolynomial (Fin d) ℂ :=
  Matrix.det (fun a b => MvPolynomial.C (if a = b then x else 0) + ∑ i : Fin d, MvPolynomial.C (A i a b) * MvPolynomial.X i)

noncomputable def prodPderivApp (d : ℕ) (p : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  (List.finRange d).foldl (fun q i => (MvPolynomial.pderiv i) q) p

noncomputable def prodOneMinusPderivApp (d : ℕ) (p : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  (List.finRange d).foldl (fun q i => q - (MvPolynomial.pderiv i) q) p

noncomputable def mixedDiscriminant (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.constantCoeff (prodPderivApp d (detSumZ d A))

noncomputable def mixedCharConstantCoeff (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.constantCoeff (prodOneMinusPderivApp d (detSumZX d A 0))

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    mixedCharConstantCoeff d A = mixedDiscriminant d A

end Audit.A2568s29
