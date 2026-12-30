import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s34

def fitsObserved {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (i, j) ∈ Ω → X i j = M i j

def isRankMinimizer {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  fitsObserved M Ω X ∧
    ∀ Y : Matrix (Fin n) (Fin n) ℝ, fitsObserved M Ω Y → Matrix.rank X ≤ Matrix.rank Y

def claim_1 : Prop :=
  ∀ (n r : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n × Fin n)),
    Matrix.rank M = r →
      (∃! X : Matrix (Fin n) (Fin n) ℝ, Matrix.rank X ≤ r ∧ fitsObserved M Ω X) →
      (isRankMinimizer M Ω M ∧
        ∀ X : Matrix (Fin n) (Fin n) ℝ, isRankMinimizer M Ω X → X = M)

end Audit.A10219s34
