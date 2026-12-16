import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s17

def cactusValue (n k : ℕ) : ℕ :=
  if n ≤ 2 * k then Nat.choose n 2
  else (n - 2 * k + 1) * Nat.choose (2 * k) 2 + Nat.choose (2 * k) 2

def claim_1 : Prop :=
  ∀ (n k s r : ℕ),
    1 ≤ s →
    2 ≤ r →
    r ≤ 2 * k →
    n = (s - 1) * (2 * k - 1) + r →
    cactusValue n k = (s - 1) * Nat.choose (2 * k) 2 + Nat.choose r 2

end Audit.A3006s17
