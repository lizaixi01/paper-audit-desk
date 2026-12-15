import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s17

/-- The quadratic form of a square complex matrix `A` at a vector `x`,
i.e. `x† A x`. -/
def qForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (x i) * A i j * x j

/-- A matrix is positive semidefinite if it is Hermitian and all its
quadratic forms (which are then real) are nonnegative. -/
def PSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin n → ℂ, 0 ≤ (qForm A x).re

/-- The fidelity of one mixed state `ρ` relative to another mixed state `σ`
is `F = (tr(√ρ σ √ρ))²`, where `√ρ` is a positive semidefinite square
root of `ρ`; the quantity is well defined (independent of the choice of
positive semidefinite square root). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (ρ σ : Matrix (Fin n) (Fin n) ℂ),
    PSD ρ → PSD σ →
    ∃ R : Matrix (Fin n) (Fin n) ℂ,
      PSD R ∧ R * R = ρ ∧
      ∀ S : Matrix (Fin n) (Fin n) ℂ,
        PSD S ∧ S * S = ρ →
        (Matrix.trace (R * σ * R)) ^ 2 = (Matrix.trace (S * σ * S)) ^ 2

end Audit.A3825s17
