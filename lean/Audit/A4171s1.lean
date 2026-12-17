import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4171s1

def isNullnormWithZero {L : Type} [Lattice L] [BoundedOrder L] (V : L → L → L) (a : L) : Prop :=
  (∀ x y, V x y = V y x) ∧
  (∀ x y z, V (V x y) z = V x (V y z)) ∧
  (∀ x₁ x₂ y, x₁ ≤ x₂ → V x₁ y ≤ V x₂ y) ∧
  (∀ x y₁ y₂, y₁ ≤ y₂ → V x y₁ ≤ V x y₂) ∧
  (∀ x, x ≤ a → V x ⊥ = x) ∧
  (∀ x, a ≤ x → V x ⊤ = x)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (V : L → L → L) (a : L),
    isNullnormWithZero V a → ∀ x : L, V x a = a

end Audit.A4171s1
