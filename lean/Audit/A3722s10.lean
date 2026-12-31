import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s10

def InTwoCoset (n x y : Nat) : Prop :=
  y < n ∧ ∃ k : Nat, y % n = (x * 2 ^ k) % n

def IsCosetLeader (n x : Nat) : Prop :=
  x < n ∧ ∀ y : Nat, InTwoCoset n x y → x ≤ y

def FirstFiveLargestCosetLeaders (n d1 d2 d3 d4 d5 : Nat) : Prop :=
  IsCosetLeader n d1 ∧
  IsCosetLeader n d2 ∧
  IsCosetLeader n d3 ∧
  IsCosetLeader n d4 ∧
  IsCosetLeader n d5 ∧
  d1 > d2 ∧ d2 > d3 ∧ d3 > d4 ∧ d4 > d5 ∧
  ∀ x : Nat, IsCosetLeader n x → d5 ≤ x →
    x = d1 ∨ x = d2 ∨ x = d3 ∨ x = d4 ∨ x = d5

def claim_1 : Prop :=
  ∀ t : Nat,
    11 ≤ 2 * t + 1 →
    let m : Nat := 2 * t + 1
    let n : Nat := 2 ^ m + 1
    let d1 : Nat := n / 3
    let d2 : Nat := (n - 3) / 6
    let d3 : Nat := d2 - 2
    let d4 : Nat := d2 - 8
    let d5 : Nat := d2 - 10
    FirstFiveLargestCosetLeaders n d1 d2 d3 d4 d5

end Audit.A3722s10
