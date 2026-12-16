import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s1

def indepSets (V : Type) [DecidableEq V] (G : SimpleGraph V) : Set (Finset V) :=
  {I | ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b}

def indepFrom (V : Type) [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def pairsJ (V : Type) [DecidableEq V] (G : SimpleGraph V) : Set (Finset V × Finset V) :=
  {p | indepFrom V G p.1 p.2 ∧ (G.induce (↑(p.1 ∪ p.2) : Set V)).IsBipartite}

def pairSize (V : Type) [DecidableEq V] (p : Finset V × Finset V) : ℕ :=
  p.1.card + p.2.card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ f : Finset V × Finset V → Finset V × Finset V,
      Set.BijOn f (Set.prod (indepSets V G) (indepSets V G)) (pairsJ V G) ∧
      ∀ p ∈ Set.prod (indepSets V G) (indepSets V G), pairSize V (f p) = pairSize V p

end Audit.A3613s1
