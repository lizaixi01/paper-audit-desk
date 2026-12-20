import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s19

open scoped Classical

def inc27 {L : Type} [Lattice L] (x y : L) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

-- Interval operations are extended arbitrarily off the indicated domain.
def laws27 {L : Type} [Lattice L] (D : L → Prop) (e : L) (f : L → L → L) : Prop :=
  (∀ x y, D x → D y → D (f x y)) ∧
  (∀ x y, D x → D y → f x y = f y x) ∧
  (∀ x y z, D x → D y → D z → f (f x y) z = f x (f y z)) ∧
  (∀ x y z, D x → D y → D z → x ≤ y → f x z ≤ f y z ∧ f z x ≤ f z y) ∧
  (∀ x, D x → f e x = x)

-- Theorem 4.1 (ii), in the order of its six cases.
noncomputable def op27 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T S : L → L → L) (x y : L) : L :=
  let mid := fun w : L => (e < w ∧ w < ⊤) ∨ (⊥ < w ∧ w ≤ e)
  let border := fun w : L => inc27 w e ∨ (e < w ∧ w < ⊤)
  if x ≤ e ∧ y ≤ e then T x y
  else if e ≤ x ∧ e ≤ y then S x y
  else if inc27 x e ∧ mid y then x
  else if mid x ∧ inc27 y e then y
  else if (inc27 x e ∧ inc27 y e) ∨ (border x ∧ y = ⊥) ∨ (x = ⊥ ∧ border y) then x ⊓ y
  else x ⊔ y

-- The hypotheses do not require a point incomparable with e.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), e ≠ ⊥ → e ≠ ⊤ →
    ∀ (T S : L → L → L), laws27 (fun x => x ≤ e) e T →
      laws27 (fun x => e ≤ x) e S →
      (∀ x y, inc27 x e → (⊥ < y ∧ y ≤ e) → inc27 x y) →
      (laws27 (fun _ => True) e (op27 e T S) ↔
       (∀ x y, ⊥ < x → x ≤ e → ⊥ < y → y ≤ e → ⊥ < T x y) ∧
       (∀ x y, e ≤ x → x < ⊤ → e ≤ y → y < ⊤ → S x y < ⊤))

end Audit.A4800s19
