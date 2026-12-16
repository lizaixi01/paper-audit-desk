import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s17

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

noncomputable def picked (L : List V) (i : ℕ) : Finset V := (L.take i).toFinset
noncomputable def dropped (L : List V) (q i : ℕ) : Finset V :=
  if i < q then ((L.drop i).take 1).toFinset else (L.drop q).toFinset

def InChild (P C X : Finset V) (L : List V) (q i : ℕ) (B : Finset V) :=
  Within (P ∪ picked L i) (C \ (picked L i ∪ dropped L q i)) B ∧
    Disjoint B (X ∪ dropped L q i)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (g : Bigraph V) (s : ℕ), 0 < s →
    ∀ P C X, Node g s P C X →
      (∃ u ∈ P, s+1 ≤ (anti g (P ∪ C) u).card) →
      ∃ p ∈ P, s+1 ≤ (anti g (P ∪ C) p).card ∧
        (∀ u ∈ P, (anti g (P ∪ C) u).card ≤ (anti g (P ∪ C) p).card) ∧
        let q := s - (anti g P p).card
        let A := anti g C p
        A.card = (anti g (P ∪ C) p).card - (anti g P p).card ∧ q+1 ≤ A.card ∧
        (∀ B, Within P C B → Bip g s B → (B ∩ A).card ≤ q) ∧
        ∀ L : List V, L.Nodup → L.toFinset = A →
          ∀ B, Within P C B → Bip g s B → ∃! i : Fin (q+1), InChild P C X L q i.val B

end Audit.A4368s17
