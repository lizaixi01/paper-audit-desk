import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4693s18

/-- A lattice L with top element ⊤ is 1-distributive if for all c, a, b ∈ L,
a ⊔ b = ⊤ implies c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b). -/
def IsOneDistributive (L : Type) [CompleteLattice L] : Prop :=
  ∀ c a b : L, a ⊔ b = ⊤ → c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

/-- A lattice L is distributive if for all a, b, c ∈ L,
a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c). -/
def IsDistributive (L : Type) [CompleteLattice L] : Prop :=
  ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)

/-- A bounded lattice L is a Boolean lattice if it is distributive and complemented. -/
def IsBooleanLattice (L : Type) [CompleteLattice L] : Prop :=
  IsDistributive L ∧ ∀ x : L, ∃ y : L, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤

/-- Proposition 4.2 of arXiv:2506.07567v1:
Let L be a complete atomistic lattice. Then L is 1-distributive iff L is a Boolean lattice. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L → (IsOneDistributive L ↔ IsBooleanLattice L)

end Audit.A4693s18
