import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s13

def paperIncomp {L : Type} [Lattice L] (x y : L) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

-- Def. 2.4 on [e,1]. Only the restriction of S to this interval is used.
def paperTConorm {L : Type} [Lattice L] (e : L) (S : L → L → L) : Prop :=
  (∀ x y, e ≤ x → e ≤ y → e ≤ S x y) ∧
  (∀ x y, e ≤ x → e ≤ y → S x y = S y x) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → S (S x y) z = S x (S y z)) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → x ≤ y → S x z ≤ S y z) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → x ≤ y → S z x ≤ S z y) ∧
  (∀ x, e ≤ x → S e x = x)

-- Def. 2.5, including preservation of binary joins.
def paperClosure {L : Type} [Lattice L] (cl : L → L) : Prop :=
  (∀ x, x ≤ cl x) ∧
  (∀ x y, cl (x ⊔ y) = cl x ⊔ cl y) ∧
  (∀ x, cl (cl x) = cl x)

-- Def. 2.7.
def paperUninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z, x ≤ y → U z x ≤ U z y) ∧
  (∀ x, U e x = x)

def paperLower {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  ⊥ < x ∧ x < e

def paperUpper {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  e < x ∧ x < ⊤

-- Theorem 3.3, page 14.
open scoped Classical in
noncomputable def paperU33 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (cl₁ cl₂ : L → L) (x y : L) : L :=
  if e ≤ x ∧ x < ⊤ ∧ e ≤ y ∧ y < ⊤ then S x y
  else if (x < e ∨ paperIncomp x e) ∧ y = e then x
  else if x = e ∧ (y < e ∨ paperIncomp y e) then y
  else if paperLower e x ∧ paperUpper e y then cl₁ x ⊓ (x ⊔ e)
  else if paperUpper e x ∧ paperLower e y then cl₁ y ⊓ (y ⊔ e)
  else if paperIncomp x e ∧ paperUpper e y then cl₂ x ⊓ (x ⊔ e)
  else if paperUpper e x ∧ paperIncomp y e then cl₂ y ⊓ (y ⊔ e)
  else if y = ⊤ ∨ x = ⊤ then ⊤
  else ⊥

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (cl₁ cl₂ : L → L),
    e ≠ ⊥ → e ≠ ⊤ → paperTConorm e S → paperClosure cl₁ → paperClosure cl₂ →
    (∀ x, ¬ e ≤ x → cl₁ x ≤ cl₂ x) →
    let U := paperU33 e S cl₁ cl₂
    let avoids : Prop :=
      (∀ x, paperLower e x → ¬ e ≤ cl₁ x) ∧ (∀ x, paperIncomp x e → ¬ e ≤ cl₂ x)
    let belowTop : Prop := ∀ x y, paperUpper e x → paperUpper e y → S x y < ⊤
    (avoids → (paperUninorm e U ↔ belowTop)) ∧
    ((∃ z, paperUpper e z) → (paperUninorm e U ↔ belowTop ∧ avoids))

end Audit.A4907s13
