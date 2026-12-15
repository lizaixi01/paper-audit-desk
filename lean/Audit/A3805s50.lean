import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s50

universe u

noncomputable def walkDistance {V : Type u} (G : SimpleGraph V) (w v : V) : ℕ :=
  sInf {n : ℕ | ∃ p : G.Walk w v, p.length = n}

def levelSet {V : Type u} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | walkDistance G w v = k}

def claim_1 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V),
    G.Connected → G.IsBipartite →
    ∀ k : ℕ, 1 ≤ k →
      levelSet G w k =
        {v | G.neighborSet v ⊆ levelSet G w (k - 1)}

end Audit.A3805s50
