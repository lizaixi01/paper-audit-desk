import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s22

/-- The set A(x) = {a ∈ A(L) | a ≤ x} of atoms below x. -/
def atomsBelow {L : Type} [CompleteLattice L] (x : L) : Set L :=
  { a : L | IsAtom a ∧ a ≤ x }

/-- A subset S of a complete lattice L is independent (Crawley-Dilworth) if
for every a ∈ S, a ⊓ sSup (S \ {a}) = ⊥. -/
def IsIndependent {L : Type} [CompleteLattice L] (S : Set L) : Prop :=
  ∀ a ∈ S, a ⊓ sSup (S \ {a}) = ⊥

/-- B is a maximal independent subset of A if B ⊆ A is independent and no strictly
larger subset of A is independent. -/
def IsMaximalIndependentIn {L : Type} [CompleteLattice L] (A B : Set L) : Prop :=
  B ⊆ A ∧ IsIndependent B ∧ ∀ C : Set L, B ⊆ C → C ⊆ A → IsIndependent C → C = B

/-- Claim after Definition 2.2 of arXiv:2412.04944v1:
If L is an atomistic complete lattice and Bx is a maximal independent subset of A(x),
then sSup Bx = x for every x ∈ L. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L →
    ∀ (x : L) (Bx : Set L),
      IsMaximalIndependentIn (atomsBelow x) Bx → sSup Bx = x

end Audit.A4369s22
