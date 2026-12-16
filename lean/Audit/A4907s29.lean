import Mathlib.Order.Defs.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s29

open scoped Classical

def r39Inc {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

def r39Closure {L : Type} [Lattice L] (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧
  (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧
  (∀ x, c (c x) = c x)

-- Only the restriction of S to [e,1] is used.
def r39Conorm {L : Type} [Lattice L] (e : L) (S : L → L → L) : Prop :=
  (∀ x y, e ≤ x → e ≤ y → e ≤ S x y) ∧
  (∀ x y, e ≤ x → e ≤ y → S x y = S y x) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → S (S x y) z = S x (S y z)) ∧
  (∀ x y z, e ≤ x → x ≤ y → e ≤ z → S x z ≤ S y z ∧ S z x ≤ S z y) ∧
  (∀ x, e ≤ x → S e x = x)

def r39Uninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z ∧ U z x ≤ U z y) ∧
  (∀ x, U e x = x)

-- Theorem 3.3, including the half-open square [e,1[².
noncomputable def r39Construct {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (cl₁ cl₂ : L → L) (x y : L) : L :=
  if e ≤ x ∧ x < ⊤ ∧ e ≤ y ∧ y < ⊤ then S x y
  else if (x < e ∨ r39Inc e x) ∧ y = e then x
  else if x = e ∧ (y < e ∨ r39Inc e y) then y
  else if ⊥ < x ∧ x < e ∧ e < y ∧ y < ⊤ then cl₁ x ⊓ (x ⊔ e)
  else if e < x ∧ x < ⊤ ∧ ⊥ < y ∧ y < e then cl₁ y ⊓ (y ⊔ e)
  else if r39Inc e x ∧ e < y ∧ y < ⊤ then cl₂ x ⊓ (x ⊔ e)
  else if e < x ∧ x < ⊤ ∧ r39Inc e y then cl₂ y ⊓ (y ⊔ e)
  else if y = ⊤ ∨ x = ⊤ then ⊤
  else ⊥

-- The six columns of Figure 5, from left to right.
def r39Row {L : Type} [Lattice L] [BoundedOrder L]
    (e x value atBot below atE above atTop inc : L) : Prop :=
  (x = ⊥ → value = atBot) ∧
  (⊥ < x ∧ x < e → value = below) ∧
  (x = e → value = atE) ∧
  (e < x ∧ x < ⊤ → value = above) ∧
  (x = ⊤ → value = atTop) ∧
  (r39Inc e x → value = inc)

-- Remark 3.9. Read the rows from top to bottom, with the legend of Remark 3.2.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (cl₁ cl₂ : L → L),
    e ≠ ⊥ → e ≠ ⊤ → r39Conorm e S → r39Closure cl₁ → r39Closure cl₂ →
    (∀ x, ¬ e ≤ x → cl₁ x ≤ cl₂ x) →
    r39Uninorm e (r39Construct e S cl₁ cl₂) →
    ∀ x y : L,
      let row := r39Row e x (r39Construct e S cl₁ cl₂ x y)
      (r39Inc e y → row ⊥ ⊥ y (cl₂ y ⊓ (y ⊔ e)) ⊤ ⊥) ∧
      (y = ⊤ → row ⊤ ⊤ y ⊤ ⊤ ⊤) ∧
      (e < y ∧ y < ⊤ → row ⊥ (cl₁ x ⊓ (x ⊔ e)) y (S x y) ⊤ (cl₂ x ⊓ (x ⊔ e))) ∧
      (y = e → row ⊥ x e x x x) ∧
      (⊥ < y ∧ y < e → row ⊥ ⊥ y (cl₁ y ⊓ (y ⊔ e)) ⊤ ⊥) ∧
      (y = ⊥ → row ⊥ ⊥ ⊥ ⊥ ⊤ ⊥)

end Audit.A4907s29
