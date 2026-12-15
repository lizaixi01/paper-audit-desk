import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s11

def decimalLength (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.digits 10 n |>.length

def decimalLengthInt (n : ℤ) : ℕ :=
  decimalLength n.natAbs

def iota (a : ℕ) : ℕ :=
  if a = 1 then 0 else a

def v (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    (p + if n.factorization p = 1 then 0 else n.factorization p)

def claim_1 : Prop :=
  ∀ (p q beta f : ℕ),
    p.Prime →
    q.Prime →
    0 < beta →
    f * q ^ beta = f * q ^ beta →
    v f = p - v (q ^ beta) ∧
    v f = p - q - iota beta ∧
    decimalLengthInt (v f : ℤ) = decimalLengthInt ((p : ℤ) - q - iota beta) ∧
    decimalLengthInt (v f : ℤ) ≥ decimalLengthInt ((p : ℤ) - q - beta)

end Audit.A3538s11
