import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s35

open Classical

def iv (a b : ℕ) : Finset ℕ := Finset.Icc a b

def triples (n : ℕ) : Set (Finset ℕ) := {G | G ⊆ iv 1 n ∧ G.card = 3}

def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then A.erase i ∪ {j} else A

def shiftFam (i j : ℕ) (G : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {B | ∃ A ∈ G, B = if shiftSet i j A ∈ G then A else shiftSet i j A}

def Kfam (n : ℕ) : Set (Finset ℕ) := {G | G ∈ triples n ∧ 2 ≤ (G ∩ iv 1 3).card}

def isoFam (n : ℕ) (G₁ G₂ : Set (Finset ℕ)) : Prop :=
  ∃ π : ℕ ≃ ℕ, (∀ m ∈ iv 1 n, π m ∈ iv 1 n) ∧ ∀ G, G ∈ G₁ ↔ G.image π ∈ G₂

def Gfam (n j k l : ℕ) : Set (Finset ℕ) :=
  {({j, k, l} : Finset ℕ)} ∪ {G | G ∈ triples n ∧ (G ∩ {j, k, l}).card = 2}

def claim_1 : Prop := ∀ n i j k l : ℕ,
  ({j, k, l} : Finset ℕ).card = 3 →
  ({j, k, l} : Finset ℕ) ⊆ iv 1 n →
  i ∈ iv 1 n →
  i ∉ ({j, k, l} : Finset ℕ) →
  ∀ G G' : Set (Finset ℕ),
    G = Gfam n j k l →
    G ⊆ triples n →
    (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
    G' = {Z | Z ∈ triples n ∧ shiftFam i j {Z} ⊆ G ∧ (shiftSet i j Z ∈ G → Z ∈ G)} →
    shiftFam i j G' = G →
    G' ≠ G →
    ∃ Z ∈ G' \ G,
      Z ⊆ iv 1 n ∧
      Z.card = 3 ∧
      i ∈ Z ∧
      j ∉ Z ∧
      Z.erase i ∪ {j} ∈ G ∧
      Z ≠ ({i, k, l} : Finset ℕ) ∧
      ∃ y ∈ iv 1 n \ ({j, k, l} : Finset ℕ),
        Z = ({i, k, y} : Finset ℕ) ∧
        (∀ w ∈ iv 1 n \ ({j, k, l} : Finset ℕ),
          w ≠ y →
            ({j, l, w} : Finset ℕ) ∈ G ∧
            ({j, l, w} : Finset ℕ) ∩ Z = ∅ ∧
            ({j, l, w} : Finset ℕ) ∉ G' ∧
            ({i, l, w} : Finset ℕ) ∈ G' ∧
            ∀ v ∈ iv 1 n \ ({j, k, l} : Finset ℕ),
              v ≠ w →
                ({j, k, v} : Finset ℕ) ∈ G ∧
                ({j, k, v} : Finset ℕ) ∩ ({j, l, w} : Finset ℕ) = ∅ ∧
                ({j, k, v} : Finset ℕ) ∉ G' ∧
                ({i, k, v} : Finset ℕ) ∈ G') ∧
        (∀ u ∈ iv 1 n \ ({j, k, l} : Finset ℕ),
          ({k, l, u} : Finset ℕ) ∈ G ∧ ({k, l, u} : Finset ℕ) ∈ G') ∧
        G = {({i, k, l} : Finset ℕ)} ∪ {G₁ | G₁ ∈ triples n ∧ (G₁ ∩ {i, k, l}).card = 2} ∧
        isoFam n G' (Kfam n)

end Audit.A3081s35
