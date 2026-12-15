import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s29

def sqMatrixAAStarHermitian {n : Nat} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * A.conjTranspose).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

noncomputable def singularValue {n : Nat} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  Real.sqrt ((sqMatrixAAStarHermitian A).eigenvalues i)

noncomputable def matrixEnergy {n : Nat} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, singularValue A i

noncomputable def graphAdjacencyMatrix {n : Nat} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  SimpleGraph.adjMatrix ℂ G

noncomputable def graphEnergy {n : Nat} (G : SimpleGraph (Fin n)) : ℝ :=
  matrixEnergy (graphAdjacencyMatrix G)

def AlmostAll (P : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → P n

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    AlmostAll fun n : Nat =>
      1 ≤ n ∧
        ∃ G : SimpleGraph (Fin n),
          graphEnergy G ≥ (1 - ε) * ((n : ℝ) / 2) * (1 + Real.sqrt (n : ℝ))

end Audit.A3672s29
