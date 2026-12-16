import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s6

def CactusValue (n k : ℕ) (v : ℕ) : Prop :=
  ∃ s r : ℕ, s ≥ 1 ∧ 2 ≤ r ∧ r ≤ 2 * k ∧
    n = (s - 1) * (2 * k - 1) + r ∧
    v = (s - 1) * Nat.choose (2 * k) 2 + Nat.choose r 2

def HOneValue (n k : ℕ) : ℕ :=
  Nat.choose k 2 + k * (n - k)

def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    (∀ v : ℕ, CactusValue n k v → HOneValue n k ≤ v) ∧
    (HOneValue n k = (n / (2 * k - 1)) * Nat.choose (2 * k) 2 +
      Nat.choose (n - (n / (2 * k - 1)) * (2 * k - 1)) 2 ↔
      ∃ s : ℕ, s ≥ 1 ∧
        n = (s - 1) * (2 * k - 1) + k ∨
        n = (s - 1) * (2 * k - 1) + (k + 1))

end Audit.A3006s6
