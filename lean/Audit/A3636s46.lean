import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s46

def adjacencyMatrix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def adjacencySpectrum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  letI : DecidableEq ℝ := Classical.decEq ℝ
  (Matrix.charpoly (adjacencyMatrix G)).roots

noncomputable def rootCount (a : ℝ) (s : Multiset ℝ) : ℕ :=
  letI : DecidableEq ℝ := Classical.decEq ℝ
  Multiset.count a s

noncomputable def componentCount {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card (SimpleGraph.ConnectedComponent G)

def componentBipartite {V : Type} (G : SimpleGraph V)
    (C : SimpleGraph.ConnectedComponent G) : Prop :=
  ∃ color : V → Bool,
    ∀ v w : V,
      G.connectedComponentMk v = C →
      G.connectedComponentMk w = C →
      G.Adj v w → color v ≠ color w

noncomputable def bipartiteComponentCount {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card {C : SimpleGraph.ConnectedComponent G // componentBipartite G C}

def regularOfDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ v : V, (Finset.univ.filter (fun w : V => G.Adj v w)).card = k

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ),
    regularOfDegree G k →
      (∀ x ∈ adjacencySpectrum G, -(k : ℝ) ≤ x ∧ x ≤ (k : ℝ)) ∧
      rootCount (-(k : ℝ)) (adjacencySpectrum G) = bipartiteComponentCount G ∧
      rootCount (k : ℝ) (adjacencySpectrum G) = componentCount G ∧
      ∀ x ∈ adjacencySpectrum G,
        x ≠ -(k : ℝ) → x ≠ (k : ℝ) →
          -(k : ℝ) < x ∧ x < (k : ℝ)

end Audit.A3636s46
