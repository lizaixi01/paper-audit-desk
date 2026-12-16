import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s22

def IsHermitianPSDComplex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin d → ℂ, 0 ≤ (∑ i, star (x i) * (∑ j, A i j * x j)).re

def RealStableBivariate (p : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0) ∧
    ∀ s : Fin 2 →₀ ℕ, (p.coeff s).im = 0

noncomputable def DeterminantalPolynomial {d : ℕ}
    (A B C : Matrix (Fin d) (Fin d) ℂ) : MvPolynomial (Fin 2) ℂ :=
  (Matrix.of fun i j =>
    MvPolynomial.X 0 * MvPolynomial.C (A i j) +
      MvPolynomial.X 1 * MvPolynomial.C (B i j) +
      MvPolynomial.C (C i j)).det

def claim_1 : Prop :=
  ∀ (d : ℕ) (p : MvPolynomial (Fin 2) ℂ),
    RealStableBivariate p → p.totalDegree = d →
      ∃ A B C : Matrix (Fin d) (Fin d) ℂ,
        IsHermitianPSDComplex A ∧ IsHermitianPSDComplex B ∧
          C.IsHermitian ∧
            (p = DeterminantalPolynomial A B C ∨
              p = -DeterminantalPolynomial A B C)

end Audit.A2568s22
