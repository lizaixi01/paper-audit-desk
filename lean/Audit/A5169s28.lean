import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s28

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

open scoped Classical

def lowBound (x : Node) (r : ℤ) := ∀ j, r < valF j → below x j
def inverseAt (r : ℤ) (x : Node) :=
  valF x=r ∨ ((∀ j, valF j≠r) ∧ lowBound x r ∧ ∀ y, lowBound y r → below y x)
def mid (x : Node) := 0 ≤ valF x ∧ valF x ≤ valF 8
def exceptional (x : Node) :=
  0 < valF x ∧ valF x < valF 8 ∧ apart x 8

-- Formula (3.1), specified by the relation U(x,y)=z.
def product (x y z : Node) : Prop :=
  if valF x ≤ 0 ∧ valF y ≤ 0 then inverseAt (valF x+valF y) z
  else if mid x ∧ mid y ∧ ¬apart x 8 ∧ ¬apart y 8 then
    inverseAt (min (valF x+valF y) (valF 8)) z
  else if (mid x ∧ (valF 8 < valF y ∨ exceptional y)) ∨
    (mid y ∧ (valF 8 < valF x ∨ exceptional x)) then z=8
  else if (valF 12 < valF x ∧ valF 8 < valF y) ∨
    (valF 12 < valF y ∧ valF 8 < valF x) then inverseAt (max (valF x) (valF y)) z
  else inverseAt (min (valF x) (valF y)) z

def claim_1 : Prop :=
  product 3 5 3 ∧ product 3 3 6 ∧ apart 3 6 ∧ below 5 3

end Audit.A5169s28
