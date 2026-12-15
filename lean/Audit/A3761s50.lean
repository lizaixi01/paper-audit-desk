import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s50

def graphConnected {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected

def graphBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

def distanceLayer {V : Type} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | (∃ p : G.Walk w v, p.length = k) ∧
    ¬ ∃ p : G.Walk w v, p.length < k}

def isolatedLayer {V : Type} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {v | v ∈ distanceLayer G w k ∧
    ∀ x : V, G.Adj v x → x ∈ distanceLayer G w (k - 1)}

def claim_1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (w : V),
    graphConnected G →
    graphBipartite G →
    ∀ k : ℕ, 1 ≤ k →
      isolatedLayer G w k =
        {v | v ∈ distanceLayer G w k ∧
          ∀ x : V, G.Adj v x → x ∈ distanceLayer G w (k - 1)} ∧
      distanceLayer G w k =
        {v | v ∈ distanceLayer G w k ∧
          ∀ x : V, G.Adj v x → x ∈ distanceLayer G w (k - 1)}

end Audit.A3761s50
