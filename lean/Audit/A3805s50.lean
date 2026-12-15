import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s50

def sphereSet {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | G.dist w v = k}

def layerEdgeSet {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) :
    Set (Sym2 V) :=
  {e | ∃ u v, e = s(u, v) ∧ G.dist w u = k ∧ G.dist w v = k - 1}

def tailEdgeSet {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) :
    Set (Sym2 V) :=
  {e | ∃ i, k ≤ i ∧ e ∈ layerEdgeSet G w i}

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V),
    G.Connected →
      sphereSet G w 0 = {w} ∧
      sphereSet G w 1 = G.neighborSet w ∧
      (∀ k u v, u ∈ sphereSet G w k → v ∈ sphereSet G w k → ¬ G.Adj u v) ∧
      G.edgeSet = tailEdgeSet G w 1 ∧
      (∀ k, 1 ≤ k → ∀ v ∈ sphereSet G w k,
        ∀ u, G.Adj v u → u ∈ sphereSet G w (k - 1))

end Audit.A3805s50
