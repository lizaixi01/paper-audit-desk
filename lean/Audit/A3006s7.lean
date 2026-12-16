import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s7

def CactusValue (n k : ℕ) (v : ℕ) : Prop :=
  ∃ s r : ℕ, s ≥ 1 ∧ 2 ≤ r ∧ r ≤ 2 * k ∧
    n = (s - 1) * (2 * k - 1) + r ∧
    v = (s - 1) * Nat.choose (2 * k) 2 + Nat.choose r 2

def claim_1 : Prop :=
  ∀ n k v : ℕ, 2 ≤ k → 3 ≤ n → n ≤ 4 * k - 3 →
    CactusValue n k v → v > n ^ 2 / 4

end Audit.A3006s7
