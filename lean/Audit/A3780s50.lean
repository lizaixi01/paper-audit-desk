import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s50

open SimpleGraph

def colorParts {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  (∀ z : V, z ∈ A ∨ z ∈ B) ∧ (∀ z ∈ A, z ∉ B) ∧
  ∀ x y : V, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

def distanceLayer {V : Type} (G : SimpleGraph V) (w : V) (k : ℕ) : Set V :=
  {z | G.dist w z = k}

noncomputable def valence {V : Type} (G : SimpleGraph V) (z : V) : ℕ :=
  (G.neighborSet z).ncard

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (w : V), colorParts G A B → w ∈ A → G.Connected →
    (∀ z, valence G z ≤ valence G w) →
      ∀ (k : ℕ) (z : V), z ∈ distanceLayer G w (k + 1) ↔
        G.neighborSet z ⊆ distanceLayer G w k

end Audit.A3780s50
