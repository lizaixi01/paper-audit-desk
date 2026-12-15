import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s101

def atom (i : Nat) : Nat → ℤ :=
  fun j => if j = i then 1 else 0

def claim_1 : Prop :=
  atom 1 = atom 22 + atom 14 + 41 • atom 13 + 39 • atom 12 +
    25 • atom 18 + 12 • atom 11 + 23 • atom 17 +
    39 • atom 10 + 27 • atom 9 + 2 • atom 5 + 307 • atom 19 +
    40 • atom 16 + 181 • atom 3 +
    343 • atom 21 - 28 • atom 30 - 12 • atom 23 -
    41 • atom 18 - 47 • atom 15 - 52 • atom 8 -
    31 • atom 20 - 61 • atom 7 - 49 • atom 6 -
    278 • atom 2 - 155 • atom 1 - 85 • atom 0

end Audit.A2892s101
