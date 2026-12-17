import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4171s17

def incompSet {L : Type} [LE L] (a : L) : Set L :=
  {x : L | ¬ x ≤ a ∧ ¬ a ≤ x}

noncomputable def V3 {L : Type} [Lattice L] [BoundedOrder L] (a p : L) (x y : L) : L := by
  classical
  exact
    if x ≤ a ∧ y ≤ a then x ⊔ y
    else if a ≤ x ∧ a ≤ y then x ⊓ y
    else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
    else if x ≤ a ∧ y ∈ incompSet a then x ⊔ (y ⊓ a)
    else if x ∈ incompSet a ∧ y ≤ a then y ⊔ (x ⊓ a)
    else if a ≤ x ∧ y ∈ incompSet a then x ⊓ (y ⊔ a)
    else if x ∈ incompSet a ∧ a ≤ y then y ⊓ (x ⊔ a)
    else if x = y then x
    else p

noncomputable def V4 {L : Type} [Lattice L] [BoundedOrder L] (a q : L) (x y : L) : L := by
  classical
  exact
    if x ≤ a ∧ y ≤ a then x ⊔ y
    else if a ≤ x ∧ a ≤ y then x ⊓ y
    else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
    else if x ≤ a ∧ y ∈ incompSet a then x ⊔ (y ⊓ a)
    else if x ∈ incompSet a ∧ y ≤ a then y ⊔ (x ⊓ a)
    else if a ≤ x ∧ y ∈ incompSet a then x ⊓ (y ⊔ a)
    else if x ∈ incompSet a ∧ a ≤ y then y ⊓ (x ⊔ a)
    else if x = y then x
    else q

noncomputable def V6 {L : Type} [Lattice L] [BoundedOrder L] (a p q : L) (x y : L) : L := by
  classical
  exact
    if x ≤ a ∧ y ≤ a then x ⊔ y
    else if a ≤ x ∧ a ≤ y then x ⊓ y
    else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
    else if x ≤ a ∧ y ∈ incompSet a then x ⊔ (y ⊓ a)
    else if x ∈ incompSet a ∧ y ≤ a then y ⊔ (x ⊓ a)
    else if a ≤ x ∧ y ∈ incompSet a then x ⊓ (y ⊔ a)
    else if x ∈ incompSet a ∧ a ≤ y then y ⊓ (x ⊔ a)
    else p ⊓ q

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a p q : L),
    a ≠ ⊥ → a ≠ ⊤ →
    incompSet a = {p, q} →
    p ≠ q →
    (p ≤ q ∨ q ≤ p) →
    p ⊓ a = q ⊓ a →
    (p ≤ q → ∀ x y : L, V6 a p q x y = V3 a p x y) ∧
    (q ≤ p → ∀ x y : L, V6 a p q x y = V4 a q x y)

end Audit.A4171s17
