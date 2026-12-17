import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4171s16

open scoped Classical

/-- `x` is incomparable with `a` in `L`. -/
def incomp {L : Type} [LE L] (a x : L) : Prop :=
  ¬ (x ≤ a) ∧ ¬ (a ≤ x)

/-- The binary operation `V_3` defined by equation (3.1) of arXiv:2007.13269v2. -/
noncomputable def V3 {L : Type} [Lattice L] (a p : L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then x ⊔ y
  else if a ≤ x ∧ a ≤ y then x ⊓ y
  else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
  else if x ≤ a ∧ incomp a y then x ⊔ (y ⊓ a)
  else if incomp a x ∧ y ≤ a then y ⊔ (x ⊓ a)
  else if a ≤ x ∧ incomp a y then x ⊓ (y ⊔ a)
  else if incomp a x ∧ a ≤ y then y ⊓ (x ⊔ a)
  else if x = y then x
  else p

/-- The binary operation `V_4` defined by equation (3.5) of arXiv:2007.13269v2. -/
noncomputable def V4 {L : Type} [Lattice L] (a q : L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then x ⊔ y
  else if a ≤ x ∧ a ≤ y then x ⊓ y
  else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
  else if x ≤ a ∧ incomp a y then x ⊔ (y ⊓ a)
  else if incomp a x ∧ y ≤ a then y ⊔ (x ⊓ a)
  else if a ≤ x ∧ incomp a y then x ⊓ (y ⊔ a)
  else if incomp a x ∧ a ≤ y then y ⊓ (x ⊔ a)
  else if x = y then x
  else q

/-- The binary operation `V_5` defined by equation (3.6) of arXiv:2007.13269v2. -/
noncomputable def V5 {L : Type} [Lattice L] (a p q : L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then x ⊔ y
  else if a ≤ x ∧ a ≤ y then x ⊓ y
  else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
  else if x ≤ a ∧ incomp a y then x ⊔ (y ⊓ a)
  else if incomp a x ∧ y ≤ a then y ⊔ (x ⊓ a)
  else if a ≤ x ∧ incomp a y then x ⊓ (y ⊔ a)
  else if incomp a x ∧ a ≤ y then y ⊓ (x ⊔ a)
  else p ⊔ q

/-- Identification following (3.6) of arXiv:2007.13269v2:
For a bounded lattice L, a ∈ L \ {0, 1}, and I_a = {p, q} with p ≠ q, p comparable to q,
and p ⊔ a = q ⊔ a: if p ≤ q then V_5 coincides with V_4, and if q ≤ p then V_5 coincides with V_3. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a p q : L),
    a ≠ ⊥ → a ≠ ⊤ →
    (∀ x : L, incomp a x ↔ x = p ∨ x = q) →
    p ≠ q → (p ≤ q ∨ q ≤ p) → p ⊔ a = q ⊔ a →
    (p ≤ q → ∀ x y : L, V5 a p q x y = V4 a q x y) ∧
    (q ≤ p → ∀ x y : L, V5 a p q x y = V3 a p x y)

end Audit.A4171s16
