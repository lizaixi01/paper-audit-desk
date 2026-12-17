import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5571s1

universe u

-- A unital quantale: a complete lattice which is also a monoid, such that
-- the monoid multiplication distributes over arbitrary suprema on both sides.
def IsUnitalQuantale (Q : Type u) [CompleteLattice Q] [Monoid Q] : Prop :=
  (∀ (p : Q) (s : Set Q), p * sSup s = sSup ((fun q => p * q) '' s)) ∧
  (∀ (s : Set Q) (q : Q), sSup s * q = sSup ((fun p => p * q) '' s))

-- Left implication: the right adjoint of the map sending p to p * q.
def quantaleLeftImp {Q : Type u} [CompleteLattice Q] [Mul Q] (r q : Q) : Q :=
  sSup {p : Q | p * q ≤ r}

-- Right implication: the right adjoint of the map sending q to p * q.
def quantaleRightImp {Q : Type u} [CompleteLattice Q] [Mul Q] (p r : Q) : Q :=
  sSup {q : Q | p * q ≤ r}

-- Proposition 2.1 of the paper, for every unital quantale:
-- (i) k ≤ y \ x iff x ≤ y iff k ≤ x / y;
-- (ii) x \ k = x = k / x;
-- (iii) (y / z) \ x = y / (z \ x);
-- (iv) (y \ x) * x ≤ y and x * (x / y) ≤ y;
-- (v) (z \ y) \ x = z \ (x * y) and x / (y / z) = (y * x) / z;
-- (vi) (z \ y) * (y \ x) ≤ z \ x and (x / y) * (y / z) ≤ x / z.
def claim_1 : Prop :=
  ∀ (Q : Type u) [CompleteLattice Q] [Monoid Q], IsUnitalQuantale Q →
    ∀ x y z : Q,
      ((1 : Q) ≤ quantaleLeftImp y x ↔ x ≤ y) ∧
      (x ≤ y ↔ (1 : Q) ≤ quantaleRightImp x y) ∧
      (quantaleLeftImp x 1 = x ∧ quantaleRightImp 1 x = x) ∧
      (quantaleLeftImp (quantaleRightImp y z) x = quantaleRightImp y (quantaleLeftImp z x)) ∧
      (quantaleLeftImp y x * x ≤ y ∧ x * quantaleRightImp x y ≤ y) ∧
      (quantaleLeftImp (quantaleLeftImp z y) x = quantaleLeftImp z (x * y) ∧
        quantaleRightImp x (quantaleRightImp y z) = quantaleRightImp (y * x) z) ∧
      (quantaleLeftImp z y * quantaleLeftImp y x ≤ quantaleLeftImp z x ∧
        quantaleRightImp x y * quantaleRightImp y z ≤ quantaleRightImp x z)

end Audit.A5571s1
