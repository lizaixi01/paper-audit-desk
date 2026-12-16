import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s15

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
    ∀ (P C X : Finset V) (lbL lbR : ℕ), Node g s P C X →
      ((shore g (P ∪ C) false).card < lbL ∨ (shore g (P ∪ C) true).card < lbR) →
      ¬ ∃ B, Within P C B ∧ Bip g s B ∧ lbL ≤ (shore g B false).card ∧
          lbR ≤ (shore g B true).card

end Audit.A4368s15
