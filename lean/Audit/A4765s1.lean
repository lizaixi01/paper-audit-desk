import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s1

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (T : L → L → L),
    (∀ x, T ⊤ x = x) →
    (∀ x y z, y ≤ z → T x y ≤ T x z) →
    (∀ x y, T x y = T y x) →
    (∀ x y z, T (T x y) z = T x (T y z)) →
    (∀ x, T x ⊤ = x) ∧
    (∀ x y z, x ≤ y → T x z ≤ T y z) ∧
    (∀ x, T ⊥ x = ⊥ ∧ T x ⊥ = ⊥) ∧
    ∀ x y, T x y ≤ x ⊓ y

end Audit.A4765s1
