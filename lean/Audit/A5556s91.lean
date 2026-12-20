import Mathlib.Order.Bounds.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5556s91

-- A bounded commutative integral residuated lattice with divisibility
-- and prelinearity. No assumption that arbitrary joins already exist.
def isBL27 {L : Type} [Lattice L] [BoundedOrder L]
    (mul imp : L → L → L) : Prop :=
  (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
  (∀ a b, mul a b = mul b a) ∧
  (∀ a, mul a ⊤ = a) ∧
  (∀ a b c, mul a b ≤ c ↔ b ≤ imp a c) ∧
  (∀ a b, mul a (imp a b) = a ⊓ b) ∧
  (∀ a b, imp a b ⊔ imp b a = ⊤)

-- Every subset has a join in the given order. The same multiplication
-- preserves it on each side. Arbitrary meets follow by joining lower bounds.
def joins27 {L : Type} [Lattice L] (mul : L → L → L) : Prop :=
  ∀ S : Set L, ∃ u : L, IsLUB S u ∧
    ∀ x : L, IsLUB ((fun y => mul x y) '' S) (mul x u) ∧
      IsLUB ((fun y => mul y x) '' S) (mul u x)

-- The commutative monoid laws for the quantale already hold by isBL27.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (mul imp : L → L → L),
    isBL27 mul imp → joins27 mul

end Audit.A5556s91
