import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5549s1

-- Nontrivial commutative unital quantale.
def quant26 {Q : Type} [CompleteLattice Q] (mul : Q → Q → Q) (k : Q) : Prop :=
  ⊥ < k ∧ (∀ x, mul k x = x) ∧ (∀ x y, mul x y = mul y x) ∧
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  ∀ (x : Q) (s : Set Q), mul x (sSup s) = sSup (mul x '' s)

-- Right adjoint of left multiplication, defined as the join of the fibre.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (mul : Q → Q → Q) (k : Q), quant26 mul k →
    ∀ p q r : Q, mul p q ≤ r ↔ p ≤ sSup {u | mul q u ≤ r}

end Audit.A5549s1
