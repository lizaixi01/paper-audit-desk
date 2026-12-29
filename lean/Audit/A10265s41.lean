import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s41

def OrthogonalMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Matrix.transpose A * A = 1

def weightProduct (N_l N : ℕ)
    (W : Fin (N_l - 1) → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (List.ofFn W).reverse.prod

def IsSingularValue (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    ∃ v : Fin N → ℝ,
      v ≠ 0 ∧ Matrix.mulVec (Matrix.transpose A * A) v = (σ ^ 2) • v

def AllSingularValuesOne (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ σ : ℝ, IsSingularValue N A σ → σ = 1

def claim_1 : Prop :=
  ∀ (N_l : ℕ), 0 < N_l →
    ∀ (N : ℕ), 0 < N →
      ∀ (W : Fin (N_l - 1) → Matrix (Fin N) (Fin N) ℝ),
        (∀ i : Fin (N_l - 1), OrthogonalMatrix N (W i)) →
          OrthogonalMatrix N (weightProduct N_l N W) ∧
            AllSingularValuesOne N (weightProduct N_l N W)

end Audit.A10265s41
