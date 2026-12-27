import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s1

noncomputable def graphDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  ((Finset.univ.filter (fun w => G.Adj v w)).card : ℝ)

noncomputable def adjacencyMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  fun v w => if G.Adj v w then (1 : ℝ) else 0

noncomputable def degreeMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun v w => if v = w then graphDegree G v else 0

noncomputable def laplacianMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  degreeMatrix G - adjacencyMatrix G

noncomputable def signlessLaplacianMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  degreeMatrix G + adjacencyMatrix G

def IsBipartiteGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ color : Fin n → Bool, ∀ v w : Fin n, G.Adj v w → color v ≠ color w

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsBipartiteGraph G ↔
      Matrix.charpoly (laplacianMatrix G) =
        Matrix.charpoly (signlessLaplacianMatrix G)

end Audit.A3111s1
