import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s1

/-- Proposition 2.1. Each of the three closure axioms is stated separately. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → L),
    (∀ x, x ≤ f x) →
    (∀ x y, f (x ⊔ y) = f x ⊔ f y) →
    (∀ x, f (f x) = f x) →
    Monotone f

end Audit.A4907s1
