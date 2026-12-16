import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s2

def indepSets {V : Type*} (G : SimpleGraph V) : Set (Set V) :=
  {s | ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b}

def indepFrom {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def inducedBipartite {V : Type*} (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ W₁ W₂ : Set V, W₁ ∪ W₂ = W ∧ Disjoint W₁ W₂ ∧
    W₁ ∈ indepSets G ∧ W₂ ∈ indepSets G

def setK {V : Type*} (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | inducedBipartite G (p.1 ∪ p.2)}

def setJ {V : Type*} (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | indepFrom G p.1 p.2 ∧ inducedBipartite G (p.1 ∪ p.2)}

def setII {V : Type*} (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | p.1 ∈ indepSets G ∧ p.2 ∈ indepSets G}

noncomputable def pairSize {V : Type*} (p : Set V × Set V) : ℕ :=
  p.1.ncard + p.2.ncard

def invMap {V : Type*} (c : Set V → Set V × Set V) (p : Set V × Set V) :
    Set V × Set V :=
  ((p.1 ∩ (c (p.1 ∪ p.2)).1) ∪ (p.2 ∩ (c (p.1 ∪ p.2)).2),
   (p.1 ∩ (c (p.1 ∪ p.2)).2) ∪ (p.2 ∩ (c (p.1 ∪ p.2)).1))

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    ∃ c : Set V → Set V × Set V,
      (∀ W : Set V, inducedBipartite G W →
        (c W).1 ∪ (c W).2 = W ∧ Disjoint (c W).1 (c W).2 ∧
        (c W).1 ∈ indepSets G ∧ (c W).2 ∈ indepSets G) ∧
      (∀ p ∈ setK G, invMap c p ∈ setK G) ∧
      (∀ p ∈ setK G, invMap c (invMap c p) = p) ∧
      (∀ p ∈ setK G, pairSize (invMap c p) = pairSize p) ∧
      (∀ p ∈ setII G, invMap c p ∈ setJ G) ∧
      (∀ p ∈ setJ G, invMap c p ∈ setII G)

end Audit.A3613s2
