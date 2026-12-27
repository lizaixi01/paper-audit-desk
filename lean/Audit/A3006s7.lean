import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s7

def g (n k : Nat) : Nat :=
  let q := (n - 2) / (2 * k - 1);
  let r := (n - 2) % (2 * k - 1) + 2;
  q * Nat.choose (2 * k) 2 + Nat.choose r 2

def claim_1 : Prop :=
  ∀ n k : Nat, 5 ≤ 2 * k + 1 → 3 ≤ n → n ≤ 4 * k - 3 →
    g n k > (n ^ 2) / 4

end Audit.A3006s7
