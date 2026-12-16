import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s24

open scoped Classical

def r24Inc {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

def r24Low {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  ⊥ < x ∧ x < e

def r24Closure {L : Type} [Lattice L] (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧
  (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧
  (∀ x, c (c x) = c x)

-- Only the restriction of S to [e, ⊤]² is used.
def r24Conorm {L : Type} [Lattice L] (e : L) (S : L → L → L) : Prop :=
  (∀ x y, e ≤ x → e ≤ y → e ≤ S x y) ∧
  (∀ x y, e ≤ x → e ≤ y → S x y = S y x) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → S (S x y) z = S x (S y z)) ∧
  (∀ x y z w, e ≤ x → e ≤ y → x ≤ z → y ≤ w → S x y ≤ S z w) ∧
  (∀ x, e ≤ x → S e x = x)

def r24Uninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z w, x ≤ z → y ≤ w → U x y ≤ U z w) ∧
  (∀ x, U e x = x)

noncomputable def r24Proposition32 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (c : L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (r24Inc e x ∨ r24Low e x) ∧ y = e then x
  else if x = e ∧ (r24Inc e y ∨ r24Low e y) then y
  else if (r24Inc e x ∨ r24Low e x) ∧ e < y then c x ⊓ (x ⊔ e)
  else if e < x ∧ (r24Inc e y ∨ r24Low e y) then c y ⊓ (y ⊔ e)
  else ⊥

-- Remark 3.3 includes ⊥ in [⊥, e) for both projection clauses.
noncomputable def r24Us {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (r24Inc e x ∨ x < e) ∧ e ≤ y then x
  else if e ≤ x ∧ (r24Inc e y ∨ y < e) then y
  else ⊥

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (c : L → L),
    e ≠ ⊥ → e ≠ ⊤ → r24Conorm e S → r24Closure c → (∀ x, c x = x) →
    (∀ x, (r24Inc e x ∨ r24Low e x) → c x ⊓ (x ⊔ e) = x ∧ ¬ e ≤ c x) ∧
    r24Proposition32 e S c = r24Us e S ∧
    r24Uninorm e (r24Us e S)

end Audit.A4907s24
