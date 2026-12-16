import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s25

def cOdd (m : Nat) : Nat :=
  2 ^ (2 * m - 3) + 2 ^ (m - 1)

def claim_1 : Prop :=
  ∀ N m : Nat, 2 ≤ m → 2 * m ≤ N → N % 2 = 1 →
    cOdd m = 2 ^ (2 * m - 3) + 2 ^ (m - 1)

end Audit.A3489s25
