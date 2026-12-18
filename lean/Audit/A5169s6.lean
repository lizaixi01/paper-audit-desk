import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s6

def regularOp {L : Type} [Lattice L] (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧ (∀ x y z, U (U x y) z = U x (U y z)) ∧
    (∀ x y z, x ≤ y → U x z ≤ U y z) ∧ (∀ x y z, x ≤ y → U z x ≤ U z y)

def twoUninorm {L : Type} [Lattice L] [BoundedOrder L]
    (U : L → L → L) (e a f : L) : Prop :=
  e ≤ a ∧ a ≤ f ∧ regularOp U ∧
    (∀ x ≤ a, U e x = x) ∧ ∀ x ≥ a, U f x = x

def uniNullnorm {L : Type} [Lattice L] [BoundedOrder L]
    (U : L → L → L) : Prop :=
  regularOp U ∧ ∃ e a : L, e < a ∧
    (∀ x ≤ a, U e x = x) ∧ ∀ x ≥ a, U x ⊤ = x

-- Remark 2.2 (i).
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L) (e a : L),
    twoUninorm U e a ⊤ → uniNullnorm U

end Audit.A5169s6
