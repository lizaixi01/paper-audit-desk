import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5570s50

def iq50 {Q : Type} [CompleteLattice Q] (m : Q → Q → Q) (k : Q) (j : Q → Q) : Prop :=
  (∀ x y z, m (m x y) z = m x (m y z)) ∧
  (∀ x, m k x = x) ∧ (∀ x, m x k = x) ∧
  (∀ x (S : Set Q), m x (sSup S) = sSup (m x '' S)) ∧
  (∀ y (S : Set Q), m (sSup S) y = sSup ((fun x => m x y) '' S)) ∧
  j k = k ∧ (∀ x, j (j x) = x) ∧
  (∀ x y, j (m x y) = m (j y) (j x)) ∧
  (∀ S : Set Q, j (sSup S) = sSup (j '' S))

noncomputable def div50 {Q : Type} [CompleteLattice Q] (m : Q → Q → Q) (r q : Q) : Q :=
  sSup {p | m p q ≤ r}

noncomputable def res50 {Q : Type} [CompleteLattice Q] (m : Q → Q → Q) (p r : Q) : Q :=
  sSup {q | m p q ≤ r}

-- Remark 3.4, first sentence. The membership of x is a x x.
-- S3 supplies the source factorization; S4 is composition.
-- Reflexivity is automatic. A diagonal also needs the target factorization.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (m : Q → Q → Q) (k : Q) (j : Q → Q), iq50 m k j →
  ∀ (X : Type) (a : X → X → Q),
    (∀ x y, a x y = m (div50 m (a x y) (a x x)) (a x x)) →
    (∀ x y z, m (div50 m (a y z) (a y y)) (a x y) ≤ a x z) →
    ∀ x y, a x y = m (a y y) (res50 m (a y y) (a x y))

end Audit.A5570s50
