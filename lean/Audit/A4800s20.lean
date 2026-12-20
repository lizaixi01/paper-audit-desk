import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s20

open scoped Classical

def apart20 {L : Type} [Lattice L] (x y : L) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

-- Only values of T on the square below e are used.
def norm20 {L : Type} [Lattice L] (e : L) (T : L → L → L) : Prop :=
  (∀ x y, x ≤ e → y ≤ e → T x y ≤ e) ∧
  (∀ x y, x ≤ e → y ≤ e → T x y = T y x) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ y → y ≤ e → z ≤ e → T x z ≤ T y z ∧ T z x ≤ T z y) ∧
  ∀ x, x ≤ e → T e x = x

def laws20 {L : Type} [Lattice L] (F : L → L → L) : Prop :=
  (∀ x y, F x y = F y x) ∧
  (∀ x y z, F (F x y) z = F x (F y z)) ∧
  ∀ x y z, x ≤ y → F x z ≤ F y z ∧ F z x ≤ F z y

def middle20 {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  (⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤)

-- D(e)' consists of these three rectangles and their transposes.
def halfD20 {L : Type} [Lattice L] [BoundedOrder L] (e x y : L) : Prop :=
  (apart20 x e ∧ y = ⊤) ∨ (⊥ < x ∧ x < e ∧ y = ⊤) ∨ (e < x ∧ y = e)

noncomputable def u20 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T R : L → L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if apart20 x e ∧ middle20 e y then x
  else if middle20 e x ∧ apart20 y e then y
  else if (apart20 x e ∧ apart20 y e) ∨ (e < x ∧ e < y) then R x y
  else if halfD20 e x y ∨ halfD20 e y x then x ⊔ y
  else x ⊓ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), e ≠ ⊥ → e ≠ ⊤ →
  ∀ T R : L → L → L, norm20 e T → laws20 R → (∀ x y, x ⊔ y ≤ R x y) →
  (∀ x y, apart20 x e → e ≤ y → y < ⊤ → apart20 x y) →
  (laws20 (u20 e T R) ∧ ∀ x, u20 e T R e x = x) ↔
    (∀ x y, ⊥ < x → x ≤ e → ⊥ < y → y ≤ e → ⊥ < T x y) ∧
    (∀ x y, x < ⊤ → y < ⊤ → R x y < ⊤)

end Audit.A4800s20
