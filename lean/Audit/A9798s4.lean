import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9798s4

def baseLaw {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ a : L, T ⊤ a = a) ∧
  (∀ a b c : L, b ≤ c → T a b ≤ T a c) ∧
  (∀ a b : L, T a b = T b a)

def pseudoLaw {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  baseLaw T ∧ ∀ a : L, T ⊥ a = ⊥

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L],
    (∃ T : L → L → L, pseudoLaw T ∧
      ∀ a b c : L, T a (b ⊔ c) = T a b ⊔ T a c) →
    ∀ c a b : L, a ⊔ b = ⊤ → c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

end Audit.A9798s4
