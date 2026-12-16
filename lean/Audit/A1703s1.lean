import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1703s1

def IsInducedMatching (V : Type*) (G : SimpleGraph V) (W : Set V) : Prop :=
  ∀ v ∈ W, ∃! u, u ∈ W ∧ G.Adj v u

def IsMaxInducedMatching (V : Type*) (G : SimpleGraph V) (W : Set V) : Prop :=
  IsInducedMatching V G W ∧
    ∀ W' : Set V, IsInducedMatching V G W' → Set.ncard W' ≤ Set.ncard W

def NoIncidentEdge (V : Type*) (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → x ∉ T ∧ y ∉ T

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (v u₁ u₂ : V),
    G.Adj v u₁ → G.Adj v u₂ → G.Adj u₁ u₂ →
    Set.ncard {w | G.Adj v w} = 2 →
    ((∃ W : Set V,
        IsMaxInducedMatching V G W ∧
        (((v ∈ W ∧ u₁ ∈ W) ∨ (v ∈ W ∧ u₂ ∈ W)) ∨
          NoIncidentEdge V G {v, u₁, u₂})) →
      (Set.ncard {w | G.Adj u₁ w} ≥ 3 ∨
        Set.ncard {w | G.Adj u₂ w} ≥ 3 →
        ∃ W : Set V,
          IsMaxInducedMatching V G W ∧
          ((v ∈ W ∧ u₁ ∈ W) ∨ (v ∈ W ∧ u₂ ∈ W))))

end Audit.A1703s1
