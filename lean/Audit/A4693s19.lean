import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4693s19

/-- A lattice L with top element ⊤ is 1-distributive if for all c, a, b ∈ L,
a ⊔ b = ⊤ implies c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b). -/
def IsOneDistributive (L : Type) [CompleteLattice L] : Prop :=
  ∀ c a b : L, a ⊔ b = ⊤ → c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

/-- A lattice L is distributive if for all a, b, c ∈ L,
a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c). -/
def IsDistributive (L : Type) [CompleteLattice L] : Prop :=
  ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)

/-- Remark 4.2 of arXiv:2506.07567v1:
If L is a complete atomistic lattice and L is 1-distributive, then L is distributive. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    IsAtomistic L → IsOneDistributive L → IsDistributive L

end Audit.A4693s19
