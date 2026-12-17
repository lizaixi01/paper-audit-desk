import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4171s10

def incompSet {L : Type} [LE L] (a : L) : Set L :=
  {x : L | ¬ x ≤ a ∧ ¬ a ≤ x}

def isNullnormWithZero {L : Type} [Lattice L] [BoundedOrder L] (V : L → L → L) (a : L) : Prop :=
  (∀ x y, V x y = V y x) ∧
  (∀ x y z, V (V x y) z = V x (V y z)) ∧
  (∀ x₁ x₂ y, x₁ ≤ x₂ → V x₁ y ≤ V x₂ y) ∧
  (∀ x y₁ y₂, y₁ ≤ y₂ → V x y₁ ≤ V x y₂) ∧
  (∀ x, x ≤ a → V x ⊥ = x) ∧
  (∀ x, a ≤ x → V x ⊤ = x)

def isIdempotentNullnorm {L : Type} [Lattice L] [BoundedOrder L] (V : L → L → L) (a : L) : Prop :=
  isNullnormWithZero V a ∧ ∀ x, V x x = x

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

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a p q : L),
    a ≠ ⊥ → a ≠ ⊤ →
    incompSet a = {p, q} →
    p ≠ q →
    p ⊓ a ≤ q ⊓ a →
    q ⊔ a ≤ p ⊔ a →
    (isIdempotentNullnorm (V3 a p) a ↔ p ⊔ a = q ⊔ a ∧ q ⊓ a = p ⊓ a)

end Audit.A4171s10
