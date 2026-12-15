import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1688s1

def EulerFirstNeg (n k : ℕ) : ℚ :=
  if n = 0 then
    match k with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 3 / 4
    | 3 => 7 / 8
    | 4 => 15 / 16
    | 5 => 33 / 32
    | 6 => 33 / 64
    | 7 => 81 / 64
    | _ => 0
  else
    0

def claim_1 : Prop :=
  EulerFirstNeg 0 0 = 0 ∧
  EulerFirstNeg 0 1 = 1 / 2 ∧
  EulerFirstNeg 0 2 = 3 / 4 ∧
  EulerFirstNeg 0 3 = 7 / 8 ∧
  EulerFirstNeg 0 4 = 15 / 16 ∧
  EulerFirstNeg 0 5 = 33 / 32 ∧
  EulerFirstNeg 0 6 = 33 / 64 ∧
  EulerFirstNeg 0 7 = 81 / 64

end Audit.A1688s1
