import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5056s15

open scoped Classical

-- Total representatives are only tested on the indicated interval.
def opOn {L : Type} [PartialOrder L] (D : L → Prop) (e : L) (F : L → L → L) : Prop :=
  (∀ x y, D x → D y → D (F x y)) ∧
  (∀ x y, D x → D y → F x y = F y x) ∧
  (∀ x y z, D x → D y → D z → F (F x y) z = F x (F y z)) ∧
  (∀ x y z, D x → D y → D z → x ≤ y → F x z ≤ F y z) ∧
  (∀ x, D x → F e x = x)

def unrelated {L : Type} [PartialOrder L] (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

noncomputable def liftJoin {L : Type} [Lattice L] (a : L) (W : L → L → L) (x y : L) :=
  if x ≤ a ∧ y ≤ a then W x y else x ⊔ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L), ⊥ < a → a < ⊤ →
    ∀ W : L → L → L, opOn (fun x => x ≤ a) ⊥ W →
      (opOn (fun _ => True) ⊥ (liftJoin a W) ↔
        ∀ x y, unrelated x a → ⊥ < y → y ≤ a → unrelated x y)

end Audit.A5056s15
