import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9802s1

def sJoin (x y : Fin 9) : Fin 9 :=
  let table : List (List (Fin 9)) :=
    [[0, 1, 2, 3, 4, 5, 6, 7, 8],
     [1, 1, 4, 3, 4, 6, 6, 8, 8],
     [2, 4, 2, 6, 4, 5, 6, 7, 8],
     [3, 3, 6, 3, 6, 6, 6, 8, 8],
     [4, 4, 4, 6, 4, 6, 6, 8, 8],
     [5, 6, 5, 6, 6, 5, 6, 7, 8],
     [6, 6, 6, 6, 6, 6, 6, 8, 8],
     [7, 8, 7, 8, 8, 7, 8, 7, 8],
     [8, 8, 8, 8, 8, 8, 8, 8, 8]]
  (table.getD x.val []).getD y.val 0

def sMeet (x y : Fin 9) : Fin 9 :=
  let table : List (List (Fin 9)) :=
    [[0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 1, 0, 1, 1, 0, 1, 0, 1],
     [0, 0, 2, 0, 2, 2, 2, 2, 2],
     [0, 1, 0, 3, 1, 0, 3, 0, 3],
     [0, 1, 2, 1, 4, 2, 4, 2, 4],
     [0, 0, 2, 0, 2, 5, 5, 5, 5],
     [0, 1, 2, 3, 4, 5, 6, 5, 6],
     [0, 0, 2, 0, 2, 5, 5, 7, 7],
     [0, 1, 2, 3, 4, 5, 6, 7, 8]]
  (table.getD x.val []).getD y.val 0

def claim_1 : Prop :=
  ∀ c a b : Fin 9, sJoin a b = 8 →
    sMeet c (sJoin a b) = sJoin (sMeet c a) (sMeet c b)

end Audit.A9802s1
