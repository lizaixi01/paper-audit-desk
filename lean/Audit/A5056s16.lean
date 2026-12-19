import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5056s16

open scoped Classical

-- Total representatives are only tested on the indicated interval.
def opOn {L : Type} [PartialOrder L] (D : L → Prop) (e : L) (F : L → L → L) : Prop :=
  (∀ x y, D x → D y → D (F x y)) ∧
  (∀ x y, D x → D y → F x y = F y x) ∧
  (∀ x y z, D x → D y → D z → F (F x y) z = F x (F y z)) ∧
  (∀ x y z, D x → D y → D z → x ≤ y → F x z ≤ F y z) ∧
  (∀ x, D x → F e x = x)

def unrelated {L : Type} [PartialOrder L] (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

-- At e = bottom no element is incomparable with e. The first two
-- conditions are empty, and the last two concern z incomparable with a.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L), ⊥ < a → a < ⊤ →
    ∀ W : L → L → L, opOn (fun u => u ≤ a) ⊥ W →
    ∀ z, unrelated z a →
      (∀ x y, ⊥ < x → x ≤ a → ⊥ < y → y ≤ a →
        (x ≤ z ∨ z ≤ x) → (y ≤ z ∨ z ≤ y) → (W x y ≤ z ∨ z ≤ W x y)) ∧
      (∀ x y, x ≤ a → y ≤ a →
        ((⊥ < x ∧ unrelated x z) ∨ (⊥ < y ∧ unrelated y z)) → unrelated (W x y) z)

end Audit.A5056s16
