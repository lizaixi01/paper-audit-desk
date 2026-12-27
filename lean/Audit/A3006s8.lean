import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s8

def g (n k : ℕ) : ℕ :=
  let m := 2 * k - 1
  let q := (n - 2) / m
  let r := (n - 2) % m + 2
  q * Nat.choose (2 * k) 2 + Nat.choose r 2

def turanTwoEdges (n : ℕ) : ℕ :=
  (n / 2) * ((n + 1) / 2)

def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 5 ≤ 2 * k + 1 → 2 * k + 1 ≤ n →
    (n = 4 * k - 2 ∨ n = 4 * k - 1) →
      g n k = turanTwoEdges n ∧ turanTwoEdges n = n ^ 2 / 4

end Audit.A3006s8
