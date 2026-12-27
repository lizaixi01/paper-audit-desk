import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s2

open scoped Classical

noncomputable def paperGraphDegree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  (Fintype.card {j : Fin n // G.Adj i j} : ℝ)

noncomputable def paperDegreeMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n => paperGraphDegree G i)

noncomputable def paperAdjacencyMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j : Fin n => if G.Adj i j then (1 : ℝ) else 0)

noncomputable def paperSignlessLaplacian (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  paperDegreeMatrix n G + paperAdjacencyMatrix n G

def paperConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  0 < n ∧ ∀ i j : Fin n, Relation.ReflTransGen G.Adj i j

def paperBipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Bool, ∀ i j : Fin n, G.Adj i j → c i ≠ c j

def paperIsEigenvalue (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v

def paperSmallestEigenvalueZero (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  paperIsEigenvalue n M 0 ∧ ∀ μ : ℝ, paperIsEigenvalue n M μ → 0 ≤ μ

def paperSimpleZeroEigenvalue (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = (0 : Fin n → ℝ) ∧
    ∀ w : Fin n → ℝ, M.mulVec w = (0 : Fin n → ℝ) → ∃ a : ℝ, w = a • v

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    paperConnected G →
      ((paperSmallestEigenvalueZero n (paperSignlessLaplacian n G) ↔ paperBipartite G) ∧
        (paperBipartite G →
          paperSimpleZeroEigenvalue n (paperSignlessLaplacian n G)))

end Audit.A3111s2
