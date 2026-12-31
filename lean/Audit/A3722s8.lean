import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s8

def IsCosetLeader (n x : Nat) : Prop :=
  x < n ∧ ∀ k : Nat, x ≤ (x * 2 ^ k) % n

def claim_1 : Prop :=
  ∀ (t x : Nat), 5 ≤ t → x % 2 = 1 →
    let n := 2 ^ (2 * t + 1) + 1
    let δ2 := (n - 3) / 6
    δ2 + 2 ≤ x → x ≤ δ2 + 2 ^ (2 * t - 4) → ¬ IsCosetLeader n x

end Audit.A3722s8
