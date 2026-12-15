import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s35

def claim_1 : Prop :=
  let p : ℕ := 2
  let s : ℕ := 2
  let q : ℕ := p ^ s
  let m : ℕ := 6
  let r : ℕ := q ^ m
  let N : ℕ := q - 1
  let n : ℕ := (r - 1) / N
  -- Global conventions: p is prime, q = p^s, r = q^m, N > 1 divides r-1, n = (r-1)/N
  Nat.Prime p ∧
  s > 0 ∧
  m > 0 ∧
  N > 1 ∧
  N ∣ (r - 1) ∧
  Nat.gcd n q = 1 ∧
  -- The irreducible cyclic code C(r,N) defined in (eqn-irrecode)
  -- is a [n, m_0, d] code over GF(q) where m_0 = multiplicative order of q modulo n
  n = 1365 ∧
  -- m_0 = 6: the multiplicative order of q mod n
  orderOf (q : ZMod n) = 6 ∧
  -- Minimum distance d = 1008
  -- Weight distribution: A_1008 = 2730, A_1056 = 1365, all other nonzero A_i = 0
  -- (A_i counts codewords of Hamming weight i; sum of A_i for i>0 = r - 1 = 4095)
  2730 + 1365 = r - 1 ∧
  -- The weights 1008 and 1056 match the formula (q-1)(r - sqrt(r))/(Nq) and (q-1)(r + 2*sqrt(r))/(Nq)
  -- from Theorem thm-e137 with sm ≡ 0 (mod 4)
  Nat.sqrt r = 64 ∧
  (q - 1) * (r - Nat.sqrt r) / (N * q) = 1008 ∧
  (q - 1) * (r + 2 * Nat.sqrt r) / (N * q) = 1056 ∧
  -- Multiplicities match the theorem: 2(r-1)/3 and (r-1)/3
  2 * (r - 1) / 3 = 2730 ∧
  (r - 1) / 3 = 1365 ∧
  -- gcd((r-1)/(q-1), N) = 3, confirming the case of Theorem thm-e137
  Nat.gcd ((r - 1) / (q - 1)) N = 3 ∧
  -- p ≡ 2 (mod 3), sm = 12 ≡ 0 (mod 4)
  p % 3 = 2 ∧
  s * m % 4 = 0

end Audit.A3443s35
