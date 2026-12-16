import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s1

def stablePoly {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

def realStablePoly {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  stablePoly p ∧ ∃ q : MvPolynomial (Fin m) ℝ, MvPolynomial.map Complex.ofRealHom q = p

def psdHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin d → ℂ, 0 ≤ (dotProduct (star x) (A.mulVec x)).re

noncomputable def detSumPoly (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (fun j k : Fin d =>
    ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (A i j k))

def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, psdHermitian (A i)) → realStablePoly (detSumPoly d m A)

end Audit.A2568s1
