import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Algebra.Group.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5570s1

-- Section 2, (2.1) and the two adjunctions immediately following it.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] [Monoid Q],
    (∀ (p : Q) (S : Set Q), p * sSup S = sSup ((fun q => p * q) '' S)) →
    (∀ (q : Q) (S : Set Q), sSup S * q = sSup ((fun p => p * q) '' S)) →
    ∀ (p q r : Q),
      (p * q ≤ r ↔ p ≤ sSup {a : Q | a * q ≤ r}) ∧
      (p * q ≤ r ↔ q ≤ sSup {b : Q | p * b ≤ r})

end Audit.A5570s1
