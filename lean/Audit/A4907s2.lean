import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s2

/-- Proposition 2.2. Each of the three interior axioms is stated separately. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → L),
    (∀ x, f x ≤ x) →
    (∀ x y, f (x ⊓ y) = f x ⊓ f y) →
    (∀ x, f (f x) = f x) →
    Monotone f

end Audit.A4907s2
