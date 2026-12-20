import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5553s63

-- Nontrivial commutative unital quantale.
def quant26 {Q : Type} [CompleteLattice Q] (mul : Q → Q → Q) (k : Q) : Prop :=
  ⊥ < k ∧ (∀ x, mul k x = x) ∧ (∀ x y, mul x y = mul y x) ∧
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  ∀ (x : Q) (s : Set Q), mul x (sSup s) = sSup (mul x '' s)

-- Keep the printed j in every summand of v.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (mul : Q → Q → Q) (k : Q), quant26 mul k →
    (∀ p q, p ⊔ q = k → mul p q = ⊥ → p = k ∨ q = k) →
    (∀ p q, mul p q = k ↔ p = k ∧ q = k) →
    ∀ (I : Type) (p q : I → Q), (⨆ i, mul (p i) (q i)) = k →
    (∀ i j, i ≠ j → mul (p i) (q j) = ⊥) →
    ∀ j, ⊥ < mul (p j) (q j) →
    let u := mul (p j) (q j)
    let v := ⨆ i : I, ⨆ _ : i ≠ j, mul (p j) (q j)
    u ⊔ v = k ∧ mul u v = ⊥

end Audit.A5553s63
