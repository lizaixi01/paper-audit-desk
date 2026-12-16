import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s22

open scoped Classical

def r22Inc {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

def r22Low {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  ⊥ < x ∧ x < e

def r22Closure {L : Type} [Lattice L] (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧
  (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧
  (∀ x, c (c x) = c x)

-- Only the restriction of S to [e, ⊤]² is used.
def r22Conorm {L : Type} [Lattice L] (e : L) (S : L → L → L) : Prop :=
  (∀ x y, e ≤ x → e ≤ y → e ≤ S x y) ∧
  (∀ x y, e ≤ x → e ≤ y → S x y = S y x) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → S (S x y) z = S x (S y z)) ∧
  (∀ x y z w, e ≤ x → e ≤ y → x ≤ z → y ≤ w → S x y ≤ S z w) ∧
  (∀ x, e ≤ x → S e x = x)

noncomputable def r22Theorem31 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (c₁ c₂ : L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (r22Inc e x ∨ r22Low e x) ∧ y = e then x
  else if x = e ∧ (r22Inc e y ∨ r22Low e y) then y
  else if r22Low e x ∧ e < y then c₁ x ⊓ (x ⊔ e)
  else if e < x ∧ r22Low e y then c₁ y ⊓ (y ⊔ e)
  else if r22Inc e x ∧ e < y then c₂ x ⊓ (x ⊔ e)
  else if e < x ∧ r22Inc e y then c₂ y ⊓ (y ⊔ e)
  else ⊥

-- Remark 3.1, equivalently the cells of Figure 1 (horizontal x, vertical y).
def r22Figure1 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (c₁ c₂ : L → L) (U : L → L → L) : Prop :=
  ∀ x y,
    (e < x ∧ e < y → U x y = S x y) ∧
    (x = e ∧ y = e → U x y = e) ∧
    ((x ≠ ⊥ ∧ x ≠ e) ∧ y = e → U x y = x) ∧
    (x = e ∧ (y ≠ ⊥ ∧ y ≠ e) → U x y = y) ∧
    (r22Low e x ∧ e < y → U x y = c₁ x ⊓ (x ⊔ e)) ∧
    (e < x ∧ r22Low e y → U x y = c₁ y ⊓ (y ⊔ e)) ∧
    (r22Inc e x ∧ e < y → U x y = c₂ x ⊓ (x ⊔ e)) ∧
    (e < x ∧ r22Inc e y → U x y = c₂ y ⊓ (y ⊔ e)) ∧
    (x = ⊥ ∨ y = ⊥ ∨ (r22Inc e x ∧ r22Inc e y) ∨
      ((r22Inc e x ∨ r22Low e x) ∧ r22Low e y) ∨
      (r22Low e x ∧ (r22Inc e y ∨ r22Low e y)) → U x y = ⊥)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (c₁ c₂ : L → L),
    e ≠ ⊥ → e ≠ ⊤ → r22Conorm e S → r22Closure c₁ → r22Closure c₂ →
    (∀ x, ¬ e ≤ x → c₁ x ≤ c₂ x) →
    (∀ x, r22Low e x → ¬ e ≤ c₁ x) →
    (∀ x, r22Inc e x → ¬ e ≤ c₂ x) →
    ∀ U : L → L → L, U = r22Theorem31 e S c₁ c₂ ↔ r22Figure1 e S c₁ c₂ U

end Audit.A4907s22
