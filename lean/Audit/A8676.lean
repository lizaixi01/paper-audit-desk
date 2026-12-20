import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8676

open scoped Classical

def IsAtomicMonoid (H : Type) [Monoid H] : Prop :=
  ∀ a : H, a ≠ 1 → ∃ l : List H, (∀ u ∈ l, Irreducible u) ∧ l.prod = a

noncomputable def lengthsSet {H : Type} [Monoid H] (a : H) : Set ℕ :=
  {n : ℕ | ∃ l : List H, (∀ u ∈ l, Irreducible u) ∧ l.prod = a ∧ l.length = n}

def HalfFactorial (H : Type) [Monoid H] : Prop :=
  ∀ a : H, (lengthsSet a).Subsingleton

def claim_1 : Prop :=
  ∀ (H : Type) [Monoid H], IsAtomicMonoid H →
    HalfFactorial H ∨ ∀ N : ℕ, ∃ a : H, N < (lengthsSet a).ncard

end Audit.A8676
