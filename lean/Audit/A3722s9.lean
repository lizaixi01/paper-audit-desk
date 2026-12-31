import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s9

def paperN (t : Nat) : Nat := 2 ^ (2 * t + 1) + 1
def delta1 (t : Nat) : Nat := paperN t / 3
def delta2 (t : Nat) : Nat := (paperN t - 3) / 6
def IsCosetLeaderMod (n x : Nat) : Prop :=
  x < n ∧ ∀ k : Nat, x ≤ (2 ^ k * x) % n
def claim_1 : Prop :=
  ∀ t : Nat, t ≥ 5 → ∀ x : Nat,
    Odd x → delta2 t < x → x ≠ delta1 t → ¬ IsCosetLeaderMod (paperN t) x

end Audit.A3722s9
