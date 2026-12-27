import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.CompleteLattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9799s1

def unitalProduct {Q : Type} [CompleteLattice Q] (op : Q → Q → Q) (k : Q) : Prop :=
  (∀ x y z, op (op x y) z = op x (op y z)) ∧
  (∀ x, op k x = x) ∧ (∀ x, op x k = x) ∧
  (∀ (x : Q) (S : Set Q), op x (sSup S) = sSup ((fun y => op x y) '' S)) ∧
  (∀ (x : Q) (S : Set Q), op (sSup S) x = sSup ((fun y => op y x) '' S))

noncomputable def lImp {Q : Type} [CompleteLattice Q] (op : Q → Q → Q) (r q : Q) :=
  sSup {p : Q | op p q ≤ r}

noncomputable def rImp {Q : Type} [CompleteLattice Q] (op : Q → Q → Q) (p r : Q) :=
  sSup {q : Q | op p q ≤ r}

def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] [Nontrivial Q] (op : Q → Q → Q) (k : Q),
    unitalProduct op k → ∀ x y z : Q,
      ((k ≤ lImp op y x ↔ x ≤ y) ∧ (x ≤ y ↔ k ≤ rImp op x y)) ∧
      (lImp op x k = x ∧ x = rImp op k x) ∧
      lImp op (rImp op y z) x = rImp op y (lImp op z x) ∧
      (op (lImp op y x) x ≤ y ∧ op x (rImp op x y) ≤ y) ∧
      (lImp op (lImp op z y) x = lImp op z (op x y) ∧
        rImp op x (rImp op y z) = rImp op (op y x) z) ∧
      (op (lImp op z y) (lImp op y x) ≤ lImp op z x ∧
        op (rImp op x y) (rImp op y z) ≤ rImp op x z)

end Audit.A9799s1
