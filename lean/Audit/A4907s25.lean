import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s25

open scoped Classical

def r25Inc {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

def r25Low {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  ⊥ < x ∧ x < e

def r25Closure {L : Type} [Lattice L] (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧
  (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧
  (∀ x, c (c x) = c x)

-- Only the restriction of S to [e, ⊤]² is used.
def r25Conorm {L : Type} [Lattice L] (e : L) (S : L → L → L) : Prop :=
  (∀ x y, e ≤ x → e ≤ y → e ≤ S x y) ∧
  (∀ x y, e ≤ x → e ≤ y → S x y = S y x) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → S (S x y) z = S x (S y z)) ∧
  (∀ x y z w, e ≤ x → e ≤ y → x ≤ z → y ≤ w → S x y ≤ S z w) ∧
  (∀ x, e ≤ x → S e x = x)

def r25Uninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z w, x ≤ z → y ≤ w → U x y ≤ U z w) ∧
  (∀ x, U e x = x)

noncomputable def r25Theorem31 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (c₁ c₂ : L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (r25Inc e x ∨ r25Low e x) ∧ y = e then x
  else if x = e ∧ (r25Inc e y ∨ r25Low e y) then y
  else if r25Low e x ∧ e < y then c₁ x ⊓ (x ⊔ e)
  else if e < x ∧ r25Low e y then c₁ y ⊓ (y ⊔ e)
  else if r25Inc e x ∧ e < y then c₂ x ⊓ (x ⊔ e)
  else if e < x ∧ r25Inc e y then c₂ y ⊓ (y ⊔ e)
  else ⊥

noncomputable def r25Remark34 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (c : L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (x < e ∧ e ≤ y) ∨ (r25Inc e x ∧ y = e) then x
  else if (e ≤ x ∧ y < e) ∨ (x = e ∧ r25Inc e y) then y
  else if r25Inc e x ∧ e < y then c x ⊓ (x ⊔ e)
  else if e < x ∧ r25Inc e y then c y ⊓ (y ⊔ e)
  else ⊥

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (c : L → L),
    e ≠ ⊥ → e ≠ ⊤ → r25Conorm e S → r25Closure c →
    let U := r25Remark34 e S c
    U = r25Theorem31 e S id c ∧
    (r25Uninorm e U ↔ ∀ x, r25Inc e x → ¬ e ≤ c x) ∧
    (r25Uninorm e U → ∀ x y, e < x → y < e → U x y = y)

end Audit.A4907s25
