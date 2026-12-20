import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5553s23

-- Nontrivial commutative unital quantale.
def quant26 {Q : Type} [CompleteLattice Q] (mul : Q → Q → Q) (k : Q) : Prop :=
  ⊥ < k ∧ (∀ x, mul k x = x) ∧ (∀ x y, mul x y = mul y x) ∧
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  ∀ (x : Q) (s : Set Q), mul x (sSup s) = sSup (mul x '' s)

def block26 {Q X Y Z : Type} [CompleteLattice Q] (f : X → Y → Q) (r : Z → Z → Q) :
    Sum X Z → Sum Y Z → Q
  | .inl x, .inl y => f x y
  | .inr x, .inr y => r x y
  | _, _ => ⊥

def comp26 {Q X Y Z : Type} [CompleteLattice Q] (mul : Q → Q → Q)
    (g : Y → Z → Q) (f : X → Y → Q) (x : X) (z : Z) := ⨆ y, mul (g y z) (f x y)

-- (2.vi) requires an endorelation on the repeated summand for the
-- right side to type-check. No idempotence assumption is added.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (mul : Q → Q → Q) (k : Q), quant26 mul k →
  ∀ (X Y Z : Type) (f : X → Y → Q) (g : Y → Z → Q) (r : Z → Z → Q),
    block26 (comp26 mul g f) r = comp26 mul (block26 g r) (block26 f r)

end Audit.A5553s23
