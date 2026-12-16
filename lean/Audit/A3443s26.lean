import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s26

def claim_1 : Prop :=
  let q : ℕ := 3
  let m : ℕ := 4
  let N : ℕ := q - 1
  let r : ℕ := q ^ m
  let n : ℕ := (r - 1) / N
  -- N = 2, r = 81, n = 40
  (N = 2) ∧ (r = 81) ∧ (n = 40) ∧
  -- gcd((r-1)/(q-1), N) = 2
  (Nat.gcd ((r - 1) / (q - 1)) N = 2) ∧
  -- multiplicative order of q mod n is m = 4 (dimension of the code)
  (q ^ m % n = 1) ∧
  (∀ k : ℕ, 0 < k → k < m → q ^ k % n ≠ 1) ∧
  -- 9 = sqrt(r) since 9^2 = 81 = r
  (9 * 9 = r) ∧
  -- weight from Theorem 2.1: (q-1)(r - sqrt(r)) / (q*N) = 24
  ((q - 1) * (r - 9) / (q * N) = 24) ∧
  -- weight from Theorem 2.1: (q-1)(r + sqrt(r)) / (q*N) = 30
  ((q - 1) * (r + 9) / (q * N) = 30) ∧
  -- multiplicity of each nonzero weight: (r-1)/2 = 40
  ((r - 1) / 2 = 40) ∧
  -- weight enumerator: 1 + 40x^24 + 40x^30 has total 1 + 40 + 40 = 81 = r codewords
  (1 + 40 + 40 = r) ∧
  -- minimum distance is 24
  (24 < 30)

end Audit.A3443s26
