import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s13

def claim_1 : Prop :=
  ∀ n k : ℕ,
    5 ≤ 2 * k + 1 →
    2 * k + 1 ≤ n →
    (∃ s r : ℕ,
      2 ≤ s ∧
      (r = k ∨ r = k + 1) ∧
      n = (s - 1) * (2 * k - 1) + r) →
    n < 4 * k →
    n = 3 * k - 1 ∨ n = 3 * k

end Audit.A3006s13
