import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s19

/-- An element c in a complete lattice L is compact if whenever c ≤ sSup S,
there exists a finite subset T ⊆ S with c ≤ sSup T. -/
def IsCompact {L : Type} [CompleteLattice L] (c : L) : Prop :=
  ∀ S : Set L, c ≤ sSup S → ∃ T : Finset L, (T : Set L) ⊆ S ∧ c ≤ sSup (T : Set L)

/-- A complete lattice L is algebraic if every element is a join of compact elements. -/
def IsAlgebraic (L : Type) [CompleteLattice L] : Prop :=
  ∀ x : L, ∃ K : Set L, (∀ c ∈ K, IsCompact c) ∧ sSup K = x

/-- The set A(x) = {a ∈ A(L) | a ≤ x} of atoms below x. -/
def atomsBelow {L : Type} [CompleteLattice L] (x : L) : Set L :=
  { a : L | IsAtom a ∧ a ≤ x }

/-- Claim after Definition 2.1 of arXiv:2412.04944v1:
Every atomistic complete lattice is algebraic, and sSup A(x) = x for every x ∈ L. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L →
    IsAlgebraic L ∧ ∀ x : L, sSup (atomsBelow x) = x

end Audit.A4369s19
