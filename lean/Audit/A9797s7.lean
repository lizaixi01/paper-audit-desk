import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9797s7

def pieces {A B L : Type} [PartialOrder A] [PartialOrder B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  (∀ a a', i a ≤ i a' ↔ a ≤ a') ∧ (∀ b b', j b ≤ j b' ↔ b ≤ b') ∧
  ∀ x : L, x ∈ Set.range i ∨ x ∈ Set.range j

def isGlued {A B L : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  pieces i j ∧ i ⊤ = j ⊥

def oneLaw (L : Type) [Lattice L] [OrderTop L] : Prop :=
  ∀ c a b : L, a ⊔ b = ⊤ → c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

def claim_1 : Prop :=
  ∀ (A B : Type) [CompleteLattice A] [CompleteLattice B] [Nontrivial A] [Nontrivial B]
    (L : Type) [CompleteLattice L] (i : A → L) (j : B → L),
    isGlued i j → (oneLaw L ↔ oneLaw B)

end Audit.A9797s7
