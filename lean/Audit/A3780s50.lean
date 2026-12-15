import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s50

def distLayer {V : Type*} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | G.dist w v = k}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (k : ℕ),
    G.Connected →
    (∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v) →
    1 ≤ k →
    distLayer G w k = {v | G.neighborSet v ⊆ distLayer G w (k - 1)}

end Audit.A3780s50
