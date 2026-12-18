import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3224s76

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ k ^ 2 + k + 1 →
    (∀ m : ℕ, 1 ≤ m → n ≤ m ^ 2 + m + 1 → k ≤ m) →
    k ^ 2 + 2 ≤ n + k ∧ n ≤ k ^ 2 + k + 1

end Audit.A3224s76
