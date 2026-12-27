import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s6

def hOne (n k : Nat) : Nat :=
  Nat.choose k 2 + k * (n - k)

def gCactus (n k : Nat) : Nat :=
  let m := 2 * k - 1
  let q := (n - 2) / m
  let r := (n - 2) % m + 2
  q * Nat.choose (2 * k) 2 + Nat.choose r 2

def claim_1 : Prop :=
  ∀ (n k : Nat),
    5 ≤ 2 * k + 1 →
    k ≤ n →
      hOne n k ≤ gCactus n k ∧
        ((∃ s r : Nat,
            1 ≤ s ∧
            2 ≤ r ∧
            r ≤ 2 * k ∧
            n = (s - 1) * (2 * k - 1) + r ∧
            (r = k ∨ r = k + 1)) →
          hOne n k = gCactus n k)

end Audit.A3006s6
