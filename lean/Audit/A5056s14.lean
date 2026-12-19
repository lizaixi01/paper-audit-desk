import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5056s14

open scoped Classical

-- Total representatives are only tested on the indicated interval.
def opOn {L : Type} [PartialOrder L] (D : L → Prop) (e : L) (F : L → L → L) : Prop :=
  (∀ x y, D x → D y → D (F x y)) ∧
  (∀ x y, D x → D y → F x y = F y x) ∧
  (∀ x y z, D x → D y → D z → F (F x y) z = F x (F y z)) ∧
  (∀ x y z, D x → D y → D z → x ≤ y → F x z ≤ F y z) ∧
  (∀ x, D x → F e x = x)

def unrelated {L : Type} [PartialOrder L] (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

noncomputable def liftMeet {L : Type} [Lattice L] (b : L) (V : L → L → L) (x y : L) :=
  if b ≤ x ∧ b ≤ y then V x y else x ⊓ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L), ⊥ < b → b < ⊤ →
    ∀ V : L → L → L, opOn (fun x => b ≤ x) ⊤ V →
      (opOn (fun _ => True) ⊤ (liftMeet b V) ↔
        ∀ x y, unrelated x b → b ≤ y → y < ⊤ → unrelated x y)

end Audit.A5056s14
