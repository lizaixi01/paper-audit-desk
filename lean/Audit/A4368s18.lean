import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s18

open Finset
open scoped Classical

structure Bigraph (V : Type) where
  side : V → Bool
  adj : V → V → Prop
  symm : ∀ x y, adj x y → adj y x
  cross : ∀ x y, adj x y → side x ≠ side y

variable {V : Type} [Fintype V]

noncomputable def shore (g : Bigraph V) (B : Finset V) (k : Bool) :=
  B.filter fun v => g.side v = k

noncomputable def anti (g : Bigraph V) (B : Finset V) (u : V) :=
  B.filter fun v => g.side u ≠ g.side v ∧ ¬ g.adj u v

def Bip (g : Bigraph V) (s : ℕ) (B : Finset V) :=
  ∀ u ∈ B, (anti g B u).card ≤ s

def MaxBip (g : Bigraph V) (s : ℕ) (B : Finset V) :=
  Bip g s B ∧ ∀ D, B ⊂ D → ¬ Bip g s D

def Node (g : Bigraph V) (s : ℕ) (P C X : Finset V) :=
  Bip g s P ∧ Disjoint P C ∧ Disjoint P X ∧ Disjoint C X ∧
  ∀ u, u ∈ C ∪ X ↔ u ∉ P ∧ Bip g s (insert u P)

def Within (P C B : Finset V) := P ⊆ B ∧ B ⊆ P ∪ C

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (g : Bigraph V) (s : ℕ), 0 < s →
    ∀ P C X, Node g s P C X → ¬ Bip g s (P ∪ C) →
      (∀ u ∈ P, (anti g (P ∪ C) u).card ≤ s) →
      ∃ p ∈ C, (∀ v ∈ P ∪ C, (anti g (P ∪ C) v).card ≤ (anti g (P ∪ C) p).card) ∧
        ∀ B, Within P C B → Bip g s B →
          ((Within (insert p P) (C.erase p) B ∧ Disjoint B X) ↔ p ∈ B) ∧
          ((Within P (C.erase p) B ∧ Disjoint B (insert p X)) ↔ p ∉ B)

end Audit.A4368s18
