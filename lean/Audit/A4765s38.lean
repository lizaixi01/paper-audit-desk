import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s38

abbrev Point := Fin 10

def level : Point → ℕ := ![0, 1, 2, 3, 3, 3, 4, 5, 5, 6]

def meetPoint (x y : Point) : Point :=
  if x = y then x else if level x < level y then x
  else if level y < level x then y else if level x = 3 then 2 else 6

def tableSeven : Point → Point → Point :=
  ![![0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,1,1,1,1,1,1,1],
    ![0,1,1,2,2,2,2,2,2,2],
    ![0,1,2,2,2,2,2,3,3,3],
    ![0,1,2,2,2,2,2,4,4,4],
    ![0,1,2,2,2,2,2,5,5,5],
    ![0,1,2,2,2,2,2,6,6,6],
    ![0,1,2,3,4,5,6,7,6,7],
    ![0,1,2,3,4,5,6,6,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]

def lowerMap (x : Point) : Point := if x = 2 then 1 else 0

def constructed (x y : Point) : Point :=
  if 6 < x.val ∧ 6 < y.val then meetPoint x y
  else if 2 < x.val ∧ x.val ≤ 6 ∧ 2 < y.val ∧ y.val ≤ 6 then 2
  else if 0 < x.val ∧ x.val ≤ 2 ∧ 0 < y.val ∧ y.val ≤ 2 then
    meetPoint (lowerMap x) (lowerMap y)
  else meetPoint x y

def claim_1 : Prop := ∀ x y, constructed x y = tableSeven x y

end Audit.A4765s38
