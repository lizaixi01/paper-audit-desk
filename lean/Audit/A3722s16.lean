import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s16

def deltaTwo (t : Nat) : Nat :=
  2 ^ (4 * t - 1) + (2 ^ (4 * t) - 1) / 5

def binaryCyclotomicCosetMod (n a : Nat) : Set Nat :=
  { y : Nat | ∃ k : Nat, y = (a * 2 ^ k) % n }

def isBinaryCosetLeader (n x : Nat) : Prop :=
  x ∈ binaryCyclotomicCosetMod n x ∧
    ∀ y : Nat, y ∈ binaryCyclotomicCosetMod n x → x ≤ y

def claim_1 : Prop :=
  ∀ (t : Nat), 2 ≤ t → ∀ (x : Nat),
    x % 2 = 1 →
    (deltaTwo t + 2 ≤ x ∧ x ≤ deltaTwo t + 3 * 2 ^ (4 * t - 5)) →
    ¬ isBinaryCosetLeader (2 ^ (4 * t + 2) + 1) x

end Audit.A3722s16
