import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s1

noncomputable def detSumPoly (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (fun i j => ∑ k, MvPolynomial.X k * MvPolynomial.C (A k i j))

def IsHermitianPSD (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.conjTranspose = A ∧
    ∀ x : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * A i j * (x j)).re

def IsRealStable (m : ℕ) (p : MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) → p.eval z ≠ 0) ∧
    ∀ σ, (p.coeff σ).im = 0

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
    (∀ i, IsHermitianPSD n (A i)) →
      IsRealStable m (detSumPoly n m A)

end Audit.A2568s1
