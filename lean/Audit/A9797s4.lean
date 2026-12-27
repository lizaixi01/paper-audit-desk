import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9797s4

def pieces {A B L : Type} [PartialOrder A] [PartialOrder B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  (∀ a a', i a ≤ i a' ↔ a ≤ a') ∧ (∀ b b', j b ≤ j b' ↔ b ≤ b') ∧
  ∀ x : L, x ∈ Set.range i ∨ x ∈ Set.range j

def isGlued {A B L : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  pieces i j ∧ i ⊤ = j ⊥

def isOrdinal {A B L : Type} [PartialOrder A] [PartialOrder B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  pieces i j ∧ ∀ a b, i a < j b

def claim_1 : Prop :=
  ∀ (A B : Type) [CompleteLattice A] [CompleteLattice B] [Nontrivial A] [Nontrivial B]
    (L : Type) [PartialOrder L] (i : A → L) (j : B → L),
    (isOrdinal i j ∨ isGlued i j) →
    ∀ S : Set L, (∃ a, IsGLB S a) ∧ (∃ b, IsLUB S b)

end Audit.A9797s4
