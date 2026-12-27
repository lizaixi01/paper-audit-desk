import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9798s2

def oneLaw (L : Type) [Lattice L] [OrderTop L] : Prop :=
  ∀ c a b : L, a ⊔ b = ⊤ → c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

def fullLaw (L : Type) [Lattice L] : Prop :=
  ∀ c a b : L, c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

def topIrred (L : Type) [Lattice L] [OrderTop L] : Prop :=
  ∀ x y : L, (⊤ : L) = x ⊔ y → (⊤ : L) = x ∨ (⊤ : L) = y

def claim_1 : Prop :=
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L], fullLaw L → oneLaw L) ∧
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
    oneLaw L ∧ ¬ fullLaw L) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L], topIrred L → oneLaw L)

end Audit.A9798s2
