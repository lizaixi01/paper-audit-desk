import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4296s4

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

-- Preserve the overlapping closed rectangles as simultaneous equations.
def strip (e x y : L) : Prop :=
  (x ≤ e ∧ e ≤ y) ∨ (e ≤ x ∧ y ≤ e) ∨ (apart e x ∧ apart e y)

def rules [BoundedOrder L] (e : L) (S u : L → L → L) : Prop :=
  ∀ x y,
    (e ≤ x ∧ e ≤ y → u x y = S x y) ∧
    (strip e x y → u x y = x ⊓ y) ∧
    (e ≤ x ∧ apart e y → u x y = y) ∧
    (apart e x ∧ e ≤ y → u x y = x) ∧
    (¬ (e ≤ x ∧ e ≤ y) → ¬ strip e x y →
      ¬ (e ≤ x ∧ apart e y) → ¬ (apart e x ∧ e ≤ y) → u x y = ⊥)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), e ≠ ⊥ → e ≠ ⊤ →
    ((∀ x y, apart e x → apart e y → x ⊓ y < e) ∨
      (∀ x y, apart e x → apart e y → apart e (x ⊓ y))) →
    ∀ S : L → L → L, intervalLaws (fun x => e ≤ x) e S →
      ∃ u : L → L → L, rules e S u ∧ unitalOp e u

end Audit.A4296s4
