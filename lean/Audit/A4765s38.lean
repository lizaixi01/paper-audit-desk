import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s38

-- Figure 3, in column order 0 a b c d h g e f 1.
def heightL : Fin 10 → ℕ := ![0,1,2,3,3,3,4,5,5,6]

def op : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 2, 2, 2, 2, 2, 2, 2],
    ![0, 1, 2, 2, 2, 2, 2, 3, 3, 3],
    ![0, 1, 2, 2, 2, 2, 2, 4, 4, 4],
    ![0, 1, 2, 2, 2, 2, 2, 5, 5, 5],
    ![0, 1, 2, 2, 2, 2, 2, 6, 6, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 6, 8, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]


def meetL (x y : Fin 10) : Fin 10 :=
  if heightL x < heightL y then x
  else if heightL y < heightL x then y
  else if x = y then x
  else if heightL x = 3 then 2 else 6

def low (x : Fin 10) : Fin 10 := if x = 2 then 1 else 0

-- On the top interval the prescribed operation is meet.
def constructed (x y : Fin 10) : Fin 10 :=
  if 6 < x.val ∧ 6 < y.val then meetL x y
  else if 2 < x.val ∧ x.val ≤ 6 ∧ 2 < y.val ∧ y.val ≤ 6 then 2
  else if 0 < x.val ∧ x.val ≤ 2 ∧ 0 < y.val ∧ y.val ≤ 2 then meetL (low x) (low y)
  else meetL x y

def claim_1 : Prop := ∀ x y : Fin 10, op x y = constructed x y

end Audit.A4765s38
