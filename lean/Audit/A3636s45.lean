import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s45

def isGraphComponent {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∃ u, u ∈ S) ∧
  (∀ u, u ∈ S → ∀ v, v ∈ S → G.Reachable u v) ∧
  (∀ u, u ∈ S → ∀ v, G.Reachable u v → v ∈ S)

def isBipartiteGraphComponent {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  isGraphComponent G S ∧
  ∃ color : V → Bool, ∀ u, u ∈ S → ∀ v, v ∈ S → G.Adj u v → color u ≠ color v

noncomputable def graphComponentCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {S : Finset V // isGraphComponent G S}

noncomputable def bipartiteGraphComponentCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {S : Finset V // isBipartiteGraphComponent G S}

noncomputable def degreeMatrixOf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => by
    classical
    exact ((Finset.univ.filter (fun w => G.Adj v w)).card : ℝ))

noncomputable def adjacencyMatrixOf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => by
    classical
    exact if G.Adj u v then (1 : ℝ) else 0

noncomputable def laplacianOf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  degreeMatrixOf G - adjacencyMatrixOf G

noncomputable def signlessLaplacianOf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  degreeMatrixOf G + adjacencyMatrixOf G

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Matrix.rank (laplacianOf G) = Fintype.card V - graphComponentCount G ∧
    Matrix.rank (signlessLaplacianOf G) = Fintype.card V - bipartiteGraphComponentCount G

end Audit.A3636s45
