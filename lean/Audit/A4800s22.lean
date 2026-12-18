import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s22

private def incomp {L : Type} [LE L] (a b : L) : Prop :=
  ¬ a ≤ b ∧ ¬ b ≤ a

private def inIe {L : Type} [LE L] (e x : L) : Prop :=
  incomp x e

private def inD {L : Type} [Lattice L] [BoundedOrder L] (e x y : L) : Prop :=
  (inIe e x ∧ y = ⊤) ∨
  (x = ⊤ ∧ inIe e y) ∨
  (x ≤ e ∧ y = ⊤) ∨
  (x = ⊤ ∧ y ≤ e) ∨
  (e ≤ x ∧ y = e) ∨
  (x = e ∧ e ≤ y)

private def isTNormOn {L : Type} [Lattice L] [BoundedOrder L] (e : L) (Te : L → L → L) : Prop :=
  (∀ x y : L, x ≤ e → y ≤ e → Te x y ≤ e) ∧
  (∀ x y : L, x ≤ e → y ≤ e → Te x y = Te y x) ∧
  (∀ x y z : L, x ≤ e → y ≤ e → z ≤ e → Te (Te x y) z = Te x (Te y z)) ∧
  (∀ x y z : L, x ≤ e → y ≤ e → z ≤ e → y ≤ z → Te x y ≤ Te x z) ∧
  (∀ x : L, x ≤ e → Te e x = x)

private def isTSubconorm {L : Type} [Lattice L] [BoundedOrder L] (R : L → L → L) : Prop :=
  (∀ x y : L, R x y = R y x) ∧
  (∀ x y z : L, R (R x y) z = R x (R y z)) ∧
  (∀ x y z : L, y ≤ z → R x y ≤ R x z) ∧
  (∀ x y : L, x ⊔ y ≤ R x y)

private def isUninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x y z : L, y ≤ z → U x y ≤ U x z) ∧
  (∀ x : L, U e x = x)

private noncomputable def URe {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (Te R : L → L → L) (x y : L) : L := by
  letI := Classical.propDecidable
  exact
    if x ≤ e ∧ y ≤ e then Te x y
    else if inIe e x ∧ (y ≤ e ∨ (e ≤ y ∧ y < ⊤)) then x
    else if (x ≤ e ∨ (e ≤ x ∧ x < ⊤)) ∧ inIe e y then y
    else if (inIe e x ∧ inIe e y) ∨ (e < x ∧ e < y) then R x y
    else if inD e x y then x ⊔ y
    else x ⊓ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L),
    e ≠ ⊥ → e ≠ ⊤ →
    ∀ (Te R : L → L → L),
      isTNormOn e Te →
      isTSubconorm R →
      (∀ x y : L, inIe e x → e ≤ y → y < ⊤ → incomp x y) →
      (isUninorm e (URe e Te R) ↔
        ∀ x y : L, x < ⊤ → y < ⊤ → R x y < ⊤)

end Audit.A4800s22
