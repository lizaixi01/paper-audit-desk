import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s50

noncomputable def paperSphere {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | G.dist v w = k}

noncomputable def paperEdgeLayer {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) :
    Set (Sym2 V) :=
  {e | ∃ u ∈ paperSphere G w (k - 1), ∃ v ∈ paperSphere G w k,
    e = s(u, v) ∧ G.Adj u v}

noncomputable def paperEdgeTail {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) :
    Set (Sym2 V) :=
  {e | ∃ i ≥ k, e ∈ paperEdgeLayer G w i}

noncomputable def paperNewlyIsolated {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | v ∈ paperSphere G w k ∧ ∀ u, G.Adj v u → u ∈ paperSphere G w (k - 1)}

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) (G : SimpleGraph V) (w : V) (k : ℕ),
    G.Connected → G.IsBipartite →
    paperSphere G w 0 = {w} →
    paperSphere G w 1 = G.neighborSet w →
    paperEdgeTail G w 1 = G.edgeSet →
    (∀ e : Sym2 V, e ∈ paperEdgeLayer G w k →
      ¬∃ u v, e = s(u, v) ∧ u ∈ paperSphere G w k ∧ v ∈ paperSphere G w k) →
    paperNewlyIsolated G w k =
      {v | v ∈ paperSphere G w k ∧ ∀ u, G.Adj v u → u ∈ paperSphere G w (k - 1)} →
    paperSphere G w k =
      {v | v ∈ paperSphere G w k ∧ ∀ u, G.Adj v u → u ∈ paperSphere G w (k - 1)}

end Audit.A3789s50
