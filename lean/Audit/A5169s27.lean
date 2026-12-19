import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s27

-- Column order of Table 4: bottom, x1, x2, x3, x4, e1, x5, x6,
-- a, x7, x8, x9, e2, x10, x11, top.
abbrev Node := Fin 16
def valF : Node → ℤ :=
  ![-11,-8,-4,6,9,0,12,14,15,13,11,17,18,20,22,24]

-- Principal upper sets read from Figure 1, lattice L1.
def upper : Node → List ℕ :=
  ![List.range 16,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15],[3,4,8,9,10,11,12,13,14,15],
    [4,8,9,11,12,13,14,15],[4,5,6,7,8,9,11,12,13,14,15],
    [6,7,8,11,12,13,14,15],[7,11,12,13,14,15],[8,11,12,13,14,15],
    [9,12,13,14,15],[10,14,15],[11,12,13,14,15],[12,13,14,15],[13,14,15],[14,15],[15]]

def below (x y : Node) := y.val ∈ upper x
def apart (x y : Node) := ¬below x y ∧ ¬below y x

-- Definition of summand, including the strict sign test.
def termOf (x a : Node) :=
  valF x ≠ 0 ∧ valF a ≠ 0 ∧
    ∃ b : Node, valF x = valF a + valF b ∧ 0 < valF a * valF b

def claim_1 : Prop := termOf 6 3 ∧ termOf 3 3 ∧ apart 3 6

end Audit.A5169s27
