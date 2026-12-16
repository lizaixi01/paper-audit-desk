import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s2

def openNeighborhood {V : Type} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v : V | v ∉ S ∧ ∃ u ∈ S, G.Adj v u}

def closedNeighborhood {V : Type} (G : SimpleGraph V) (S : Set V) : Set V :=
  openNeighborhood G S ∪ S

def remainder {V : Type} (G : SimpleGraph V) (S : Set V) : Set V :=
  Set.univ \ closedNeighborhood G S

def containsSubgraph {V : Type} (H G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ f : V → V,
    Function.Injective f ∧
    (∀ x : V, f x ∈ S) ∧
    ∀ u v : V, H.Adj u v → G.Adj (f u) (f v)

def familyIsolating {V : Type} (G : SimpleGraph V) (𝓕 : Set (SimpleGraph V))
    (D : Set V) : Prop :=
  ∀ H ∈ 𝓕, ¬ containsSubgraph H G (remainder G D)

noncomputable def isolationNumber {V : Type} [Fintype V] (G : SimpleGraph V)
    (𝓕 : Set (SimpleGraph V)) : WithTop Nat :=
  sInf ((fun D : Set V => Set.ncard D) '' {D : Set V | familyIsolating G 𝓕 D})

def dominating {V : Type} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v : V, v ∉ D → ∃ u ∈ D, G.Adj v u

noncomputable def dominationNumber {V : Type} [Fintype V] (G : SimpleGraph V) : WithTop Nat :=
  sInf ((fun D : Set V => Set.ncard D) '' {D : Set V | dominating G D})

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    (𝓕 : Set (SimpleGraph V)) (n : Nat),
    Fintype.card V = n →
      isolationNumber G 𝓕 ≤ dominationNumber G

end Audit.A3276s2
