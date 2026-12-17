import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s63

def R1 (j : Nat) : Int := - (-1) ^ (j / 2) * (Nat.choose 63 (j / 2) : Int)
def Rc : Nat → Nat → Int
  | 0, _ => 0
  | 1, k => R1 k
  | (c + 2), k => ∑ j ∈ Finset.range (k + 1), Rc (c + 1) j
set_option maxHeartbeats 100000 in
def claim_1 : Prop := Rc 4 5 = -6840

end Audit.A4030s63
