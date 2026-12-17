import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4171s15

open scoped Classical

/-- `x` is incomparable with `a` in `L`. -/
def incomp {L : Type} [LE L] (a x : L) : Prop :=
  ¬ (x ≤ a) ∧ ¬ (a ≤ x)

/-- A nullnorm on a bounded lattice `L` with zero element `a`. -/
def IsNullnorm {L : Type} [Lattice L] [BoundedOrder L] (a : L) (V : L → L → L) : Prop :=
  (∀ x y : L, V x y = V y x) ∧
  (∀ x y z : L, V (V x y) z = V x (V y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → V x₁ y₁ ≤ V x₂ y₂) ∧
  (∀ x : L, x ≤ a → V x ⊥ = x) ∧
  (∀ x : L, a ≤ x → V x ⊤ = x)

/-- An idempotent nullnorm on a bounded lattice `L` with zero element `a`. -/
def IsIdempotentNullnorm {L : Type} [Lattice L] [BoundedOrder L] (a : L) (V : L → L → L) : Prop :=
  IsNullnorm a V ∧ ∀ x : L, V x x = x

/-- The binary operation `V_6` defined by equation (3.7) of arXiv:2007.13269v2. -/
noncomputable def V6 {L : Type} [Lattice L] (a p q : L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then x ⊔ y
  else if a ≤ x ∧ a ≤ y then x ⊓ y
  else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
  else if x ≤ a ∧ incomp a y then x ⊔ (y ⊓ a)
  else if incomp a x ∧ y ≤ a then y ⊔ (x ⊓ a)
  else if a ≤ x ∧ incomp a y then x ⊓ (y ⊔ a)
  else if incomp a x ∧ a ≤ y then y ⊓ (x ⊔ a)
  else p ⊓ q

/-- Corollary 4 (3.7) of arXiv:2007.13269v2:
Let L be a bounded lattice, a ∈ L \ {0, 1}, and I_a = {p, q} with p ≠ q and p comparable to q.
Then V_6 is an idempotent nullnorm on L with zero element a iff p ⊓ a = q ⊓ a. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a p q : L),
    a ≠ ⊥ → a ≠ ⊤ →
    (∀ x : L, incomp a x ↔ x = p ∨ x = q) →
    p ≠ q → (p ≤ q ∨ q ≤ p) →
    (IsIdempotentNullnorm a (V6 a p q) ↔ p ⊓ a = q ⊓ a)

end Audit.A4171s15
