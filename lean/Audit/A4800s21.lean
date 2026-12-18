import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s21

private def incomp {L : Type} [LE L] (a b : L) : Prop :=
  ¬ a ≤ b ∧ ¬ b ≤ a

private def inIe {L : Type} [LE L] (e x : L) : Prop :=
  incomp x e

private def inEprime {L : Type} [Lattice L] [BoundedOrder L] (e x y : L) : Prop :=
  (inIe e x ∧ y = ⊥) ∨
  (x = ⊥ ∧ inIe e y) ∨
  (e < x ∧ x < ⊤ ∧ y = ⊥) ∨
  (x = ⊥ ∧ e < y ∧ y < ⊤) ∨
  (x < e ∧ y = e) ∨
  (x = e ∧ y < e)

private def isTSubnorm {L : Type} [Lattice L] [BoundedOrder L] (F : L → L → L) : Prop :=
  (∀ x y : L, F x y = F y x) ∧
  (∀ x y z : L, F (F x y) z = F x (F y z)) ∧
  (∀ x y z : L, y ≤ z → F x y ≤ F x z) ∧
  (∀ x y : L, F x y ≤ x ⊓ y)

private def isTConormOn {L : Type} [Lattice L] [BoundedOrder L] (e : L) (Se : L → L → L) : Prop :=
  (∀ x y : L, e ≤ x → e ≤ y → e ≤ Se x y) ∧
  (∀ x y : L, e ≤ x → e ≤ y → Se x y = Se y x) ∧
  (∀ x y z : L, e ≤ x → e ≤ y → e ≤ z → Se (Se x y) z = Se x (Se y z)) ∧
  (∀ x y z : L, e ≤ x → e ≤ y → e ≤ z → y ≤ z → Se x y ≤ Se x z) ∧
  (∀ x : L, e ≤ x → Se e x = x)

private def isUninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x y z : L, y ≤ z → U x y ≤ U x z) ∧
  (∀ x : L, U e x = x)

private noncomputable def U4 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (F Se : L → L → L) (x y : L) : L := by
  letI := Classical.propDecidable
  exact
    if e ≤ x ∧ e ≤ y then Se x y
    else if (inIe e x ∧ ((e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e))) then x
    else if (((e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e)) ∧ inIe e y) then y
    else if (inIe e x ∧ inIe e y) ∨ (x < e ∧ y < e) then F x y
    else if inEprime e x y then x ⊓ y
    else x ⊔ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L),
    e ≠ ⊥ → e ≠ ⊤ →
    ∀ (F Se : L → L → L),
      isTSubnorm F →
      isTConormOn e Se →
      (∀ x y : L, inIe e x → ⊥ < y → y ≤ e → incomp x y) →
      (isUninorm e (U4 e F Se) ↔
        (∀ x y : L, ⊥ < x → ⊥ < y → ⊥ < F x y) ∧
        (∀ x y : L, e ≤ x → x < ⊤ → e ≤ y → y < ⊤ → Se x y < ⊤))

end Audit.A4800s21
