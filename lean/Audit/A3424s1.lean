import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s1

def primePower (q : Nat) : Prop :=
  ∃ p k : Nat, Nat.Prime p ∧ 0 < k ∧ q = p ^ k

def qCyclotomicCoset (q n i : Nat) : Set Nat :=
  {j | ∃ r : Nat, j = (i * q ^ r) % n}

structure BCHData (q m : Nat) (F : Type) where
  fieldF : Field F
  fintypeF : Fintype F
  minimalPolynomial : Nat → Polynomial F
  minimalPolynomialMonic : ∀ i : Nat, (minimalPolynomial i).Monic
  cosetEquality :
    ∀ i j : Nat,
      qCyclotomicCoset q (q ^ m - 1) i = qCyclotomicCoset q (q ^ m - 1) j →
        minimalPolynomial i = minimalPolynomial j

def primitiveBCHCode (F : Type) [Field F] [Fintype F]
    (q m : Nat) (minimalPolynomial : Nat → Polynomial F) (d : Nat) :
    Set (Polynomial F) :=
  {p : Polynomial F |
    p % (Polynomial.X ^ (q ^ m - 1) - 1) = 0 ∧
      ∀ i : Nat, i < d →
        ∃ z : Polynomial F, p = z * minimalPolynomial i}

def claim_1 : Prop :=
  ∀ (q m : Nat) (F : Type) (data : BCHData q m F),
    primePower q →
    1 < m →
    ∀ (d d' : Nat),
      2 ≤ d →
      d < q ^ m - 1 →
      2 ≤ d' →
      d' < q ^ m - 1 →
      qCyclotomicCoset q (q ^ m - 1) d =
        qCyclotomicCoset q (q ^ m - 1) d' →
      letI : Field F := data.fieldF
      letI : Fintype F := data.fintypeF
      primitiveBCHCode F q m data.minimalPolynomial d =
        primitiveBCHCode F q m data.minimalPolynomial d'

end Audit.A3424s1
