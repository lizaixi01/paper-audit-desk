import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5553s39

-- Nontrivial commutative unital quantale.
def quant26 {Q : Type} [CompleteLattice Q] (mul : Q → Q → Q) (k : Q) : Prop :=
  ⊥ < k ∧ (∀ x, mul k x = x) ∧ (∀ x y, mul x y = mul y x) ∧
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  ∀ (x : Q) (s : Set Q), mul x (sSup s) = sSup (mul x '' s)

-- Left adjoint, expressed through the unit and off-diagonal counit.
def map26 {Q X Y : Type} [CompleteLattice Q] (mul : Q → Q → Q) (k : Q)
    (f : X → Y → Q) : Prop :=
  ∃ g : Y → X → Q, (∀ x, k ≤ ⨆ y, mul (g y x) (f x y)) ∧
    (∀ y, (⨆ x, mul (f x y) (g y x)) ≤ k) ∧
    ∀ y z, y ≠ z → (⨆ x, mul (f x z) (g y x)) ≤ ⊥

-- Compare the displayed K with the Kleisli extension, which agrees
-- with the given map on each original row and preserves the new point.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (mul : Q → Q → Q) (k : Q), quant26 mul k →
  ∀ (X Y : Type) (p : X → Option Y → Q), map26 mul k p →
    let point := fun y : Option Y => Option.elim y k (fun _ => ⊥)
    (fun (x : Option X) (y : Option Y) =>
      Option.elim x (point y) (fun a => Option.elim y ⊥ (fun b => p a (some b)))) =
    (fun (x : Option X) (y : Option Y) => Option.elim x (point y) (fun a => p a y))

end Audit.A5553s39
