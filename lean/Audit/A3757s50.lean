import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s50

def ReachWithin (V : Type) (G : SimpleGraph V) : Nat → V → Set V
  | 0, w => {w}
  | n + 1, w =>
      ReachWithin V G n w ∪ {v | ∃ u ∈ ReachWithin V G n w, G.Adj u v}

def DistanceLayer (V : Type) (G : SimpleGraph V) (w : V) (k : Nat) : Set V :=
  if h : k = 0 then
    {w}
  else
    ReachWithin V G k w \ ReachWithin V G (k - 1) w

def PaperBipartite (V : Type) (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V,
    Disjoint A B ∧
    A ∪ B = Set.univ ∧
    ∀ ⦃u v⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

def ConnectedFrom (V : Type) (G : SimpleGraph V) (w : V) : Prop :=
  ∀ v, ∃ k, v ∈ ReachWithin V G k w

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (w : V) (k : Nat),
    PaperBipartite V G →
    ConnectedFrom V G w →
    1 ≤ k →
    DistanceLayer V G w k =
      {v : V | G.neighborSet v ⊆ DistanceLayer V G w (k - 1)}

end Audit.A3757s50
