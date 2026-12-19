import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s3

noncomputable def adjacencyMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    @ite ℝ (G.Adj i j) (Classical.propDecidable (G.Adj i j)) 1 0

noncomputable def degreeMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n =>
    (Nat.card {j : Fin n // G.Adj i j} : ℝ)

noncomputable def Aalpha {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • degreeMatrix G + (1 - α) • adjacencyMatrix G

noncomputable def spectralRadius {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x : ℝ) (v : Fin n → ℝ),
    v ≠ 0 ∧ M.mulVec v = x • v ∧ r = |x|}

def connectedGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen G.Adj i j

def isomorphicToPath {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Fin n ≃ Fin n,
    ∀ i j : Fin n,
      G.Adj i j ↔ (SimpleGraph.pathGraph n).Adj (e i) (e j)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (α : ℝ),
    (0 ≤ α ∧ α ≤ 1) → connectedGraph G →
      (spectralRadius (Aalpha G α) ≥
          spectralRadius (Aalpha (SimpleGraph.pathGraph n) α) ∧
        (spectralRadius (Aalpha G α) =
            spectralRadius (Aalpha (SimpleGraph.pathGraph n) α) ↔
          isomorphicToPath G))

end Audit.A2192s3
