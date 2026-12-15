import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s13

def IsTSubnorm (L : Type*) [Lattice L] (F : L → L → L) : Prop :=
  (∀ x y, F x y = F y x) ∧
  (∀ x y z, F (F x y) z = F x (F y z)) ∧
  (∀ x y z w, x ≤ y → z ≤ w → F x z ≤ F y w) ∧
  (∀ x y, F x y ≤ x ⊓ y)

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L] (F : L → L → L),
    IsTSubnorm L F → ∀ x : L, F ⊥ x = ⊥

end Audit.A4150s13
