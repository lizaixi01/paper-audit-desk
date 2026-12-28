import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s47

open scoped BigOperators

noncomputable def matrixNuclearNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Multiset.sum
    (Multiset.map Real.sqrt
      (Polynomial.roots (Matrix.charpoly (Matrix.transpose X * X))))

def isRealSymmetricPosSemidef {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ (i j : Fin n), X i j = X j i) ∧
    ∀ x : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * X i j * x j

def feasibleMatrices {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (Fin n × Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | isRealSymmetricPosSemidef X ∧
    ∀ (i j : Fin n), (i, j) ∈ Ω → X i j = M i j}

def isMatrixMinimizer {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (S : Set (Matrix (Fin n) (Fin n) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ S ∧ ∀ Y ∈ S, f X ≤ f Y

def claim_1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n × Fin n)),
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      isRealSymmetricPosSemidef X → matrixNuclearNorm X = Matrix.trace X) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      isMatrixMinimizer matrixNuclearNorm (feasibleMatrices M Ω) X ↔
        isMatrixMinimizer (fun Y => Matrix.trace Y) (feasibleMatrices M Ω) X)

end Audit.A10219s47
