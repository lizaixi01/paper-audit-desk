import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4296s2

variable {L : Type} [Lattice L]

def apart (e x : L) : Prop := ¬ x ≤ e ∧ ¬ e ≤ x

def intervalLaws (D : L → Prop) (e : L) (f : L → L → L) : Prop :=
  (∀ x y, D x → D y → D (f x y)) ∧
  (∀ x y, D x → D y → f x y = f y x) ∧
  (∀ x y z, D x → D y → D z → f (f x y) z = f x (f y z)) ∧
  (∀ x y z, D x → D y → D z → x ≤ y → f x z ≤ f y z ∧ f z x ≤ f z y) ∧
  (∀ x, D x → f e x = x)

def unitalOp (e : L) (u : L → L → L) : Prop :=
  (∀ x y, u x y = u y x) ∧
  (∀ x y z, u (u x y) z = u x (u y z)) ∧
  (∀ x y z, x ≤ y → u x z ≤ u y z ∧ u z x ≤ u z y) ∧
  (∀ x, u e x = x)

-- CK 3.12 as quoted, including the lower half interval in cases three and four.
noncomputable def extendS [BoundedOrder L] (e : L) (S : L → L → L) (x y : L) : L := by
  classical
  exact if x < e ∧ y < e then ⊥
    else if e ≤ x ∧ e ≤ y then S x y
    else if x ≤ e ∧ apart e y then y
    else if apart e x ∧ y ≤ e then x
    else x ⊓ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), e ≠ ⊥ → e ≠ ⊤ →
    (∀ x y, apart e x → apart e y → apart e (x ⊓ y)) →
    ∀ S : L → L → L, intervalLaws (fun x => e ≤ x) e S →
      unitalOp e (extendS e S)

end Audit.A4296s2
