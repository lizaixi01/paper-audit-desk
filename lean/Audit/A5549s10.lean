import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5549s10

-- Nontrivial commutative unital quantale.
def quant26 {Q : Type} [CompleteLattice Q] (mul : Q → Q → Q) (k : Q) : Prop :=
  ⊥ < k ∧ (∀ x, mul k x = x) ∧ (∀ x y, mul x y = mul y x) ∧
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  ∀ (x : Q) (s : Set Q), mul x (sSup s) = sSup (mul x '' s)

open scoped Classical
noncomputable def graph26 {X Y Q : Type} [CompleteLattice Q] (k : Q)
    (f : X → Y) (x : X) (y : Y) := if y = f x then k else ⊥

-- The transpose is right adjoint, and the graph assignment is faithful.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (mul : Q → Q → Q) (k : Q), quant26 mul k →
  ∀ (X Y : Type),
    (∀ f : X → Y, let g := graph26 k f
      (∀ x, k ≤ ⨆ y, mul (g x y) (g x y)) ∧
      ∀ y z, (⨆ x, mul (g x z) (g x y)) ≤ graph26 k id y z) ∧
    Function.Injective (fun f : X → Y => graph26 k f)

end Audit.A5549s10
