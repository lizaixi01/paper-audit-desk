import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s7

def regularOp {L : Type} [Lattice L] (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧ (∀ x y z, U (U x y) z = U x (U y z)) ∧
    (∀ x y z, x ≤ y → U x z ≤ U y z) ∧ (∀ x y z, x ≤ y → U z x ≤ U z y)

def twoUninorm {L : Type} [Lattice L] [BoundedOrder L]
    (U : L → L → L) (e a f : L) : Prop :=
  e ≤ a ∧ a ≤ f ∧ regularOp U ∧
    (∀ x ≤ a, U e x = x) ∧ ∀ x ≥ a, U f x = x

def nullUninorm {L : Type} [Lattice L] [BoundedOrder L]
    (U : L → L → L) : Prop :=
  regularOp U ∧ ∃ a f : L, a < f ∧
    (∀ x ≤ a, U ⊥ x = x) ∧ ∀ x ≥ a, U x f = x

-- Remark 2.2 (ii), the dual notion.
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L) (a f : L),
    twoUninorm U ⊥ a f → nullUninorm U

end Audit.A5169s7
