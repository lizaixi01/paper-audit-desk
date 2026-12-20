import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Algebra.Group.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5570s10

-- The two adjunctions characterize the implications of (2.1).
-- Each implication after Definition 3.1 uses symmetry, independently of S1.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (mul : Q → Q → Q) (k : Q)
    (rev : Q → Q) (ldiv rdiv : Q → Q → Q),
    (∀ p q r : Q, mul (mul p q) r = mul p (mul q r)) →
    (∀ p : Q, mul k p = p) →
    (∀ p : Q, mul p k = p) →
    (∀ (p : Q) (s : Set Q), mul p (sSup s) = sSup ((fun q => mul p q) '' s)) →
    (∀ (q : Q) (s : Set Q), mul (sSup s) q = sSup ((fun p => mul p q) '' s)) →
    rev k = k →
    (∀ q : Q, rev (rev q) = q) →
    (∀ p q : Q, rev (mul p q) = mul (rev q) (rev p)) →
    (∀ s : Set Q, rev (sSup s) = sSup (rev '' s)) →
    (∀ p q r : Q, mul p q ≤ r ↔ p ≤ ldiv r q) →
    (∀ p q r : Q, mul p q ≤ r ↔ q ≤ rdiv p r) →
    ∀ (X : Type) (a : X → X → Q),
      (∀ x y : X, a x y = rev (a y x)) →
      (∀ x : X, rev (a x x) = a x x) ∧
      ((∀ x y : X, a x y = mul (ldiv (a x y) (a x x)) (a x x)) →
        ∀ x y : X, a x y = mul (a y y) (rdiv (a y y) (a x y))) ∧
      ((∀ x y z : X, mul (ldiv (a y z) (a y y)) (a x y) ≤ a x z) →
        ∀ x y z : X, mul (a y z) (rdiv (a y y) (a x y)) ≤ a x z)

end Audit.A5570s10
