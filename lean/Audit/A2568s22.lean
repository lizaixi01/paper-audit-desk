import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s22

open Matrix MvPolynomial

/-- A bivariate polynomial with complex coefficients is real stable if it is
real on real points and it is nonzero whenever both coordinates have
positive imaginary part. -/
noncomputable def RealStable2 (p : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∀ z : Fin 2 → ℝ, (MvPolynomial.eval (fun i => (z i : ℂ)) p).im = 0) ∧
    ∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

/-- Positive semidefinite complex matrix. -/
def PsdComplex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin d → ℂ, 0 ≤ RCLike.re (x ⬝ᵥ (A *ᵥ x))

/-- The polynomial `det (z₁ A + z₂ B + C)` viewed as a bivariate polynomial
with complex coefficients. -/
noncomputable def detPoly {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  Matrix.det (Matrix.of fun i j =>
    (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (C i j)
      + X 0 * (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (A i j)
      + X 1 * (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (B i j))

def claim_1 : Prop :=
  ∀ (p : MvPolynomial (Fin 2) ℂ) (d : ℕ),
    RealStable2 p →
    MvPolynomial.totalDegree p = d →
    ∃ (A B C : Matrix (Fin d) (Fin d) ℂ),
      PsdComplex A ∧ PsdComplex B ∧ C.IsHermitian ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ p = s • detPoly A B C

end Audit.A2568s22
