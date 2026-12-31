import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s7

def cycCoset (n x : ℕ) : Set ℕ :=
  { y : ℕ | y < n ∧ ∃ k : ℕ, y = ((2 : ℕ) ^ k * x) % n }

def IsCosetLeader (n x : ℕ) : Prop :=
  x < n ∧ ∀ y : ℕ, y ∈ cycCoset n x → x ≤ y

def claim_1 : Prop :=
  ∀ t : ℕ, 5 ≤ t →
    let n : ℕ := 2 ^ (2 * t + 1) + 1
    let d1 : ℕ := n / 3
    let d2 : ℕ := (n - 3) / 6
    let d3 : ℕ := d2 - 2
    let d4 : ℕ := d2 - 8
    let d5 : ℕ := d2 - 10
    IsCosetLeader n d1 ∧
    IsCosetLeader n d2 ∧
    IsCosetLeader n d3 ∧
    IsCosetLeader n d4 ∧
    IsCosetLeader n d5

end Audit.A3722s7
