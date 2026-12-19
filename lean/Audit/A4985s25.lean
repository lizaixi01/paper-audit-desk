import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s25

-- Indices are in the printed order: 0, q, e, rho, s, t, m, d, 1.
def tab5 : Fin 4 → Fin 4 → Fin 9 :=
  ![![0,0,0,3],
    ![0,1,1,3],
    ![0,1,2,3],
    ![3,3,3,3]]

def tab6 : Fin 9 → Fin 9 → Fin 9 :=
  ![![0,0,0,3,4,5,6,7,8],
    ![0,1,1,3,4,5,6,8,8],
    ![0,1,2,3,4,5,6,7,8],
    ![3,3,3,3,8,8,8,8,8],
    ![4,4,4,8,8,8,8,8,8],
    ![5,5,5,8,8,7,7,8,8],
    ![6,6,6,8,8,7,7,8,8],
    ![7,7,7,8,8,8,8,8,8],
    ![8,8,8,8,8,8,8,8,8]]

-- Fig. 1.3 also places s below rho. Allow any completion of the unprinted
-- entries of the base table. The only common incomparables are t and m.
def inBase (x : Fin 9) : Prop := x.val ≤ 4
def incBoth (x : Fin 9) : Prop := x = 5 ∨ x = 6

open scoped Classical

noncomputable def extend (B : Fin 9 → Fin 9 → Fin 9) (x y : Fin 9) : Fin 9 :=
  if inBase x ∧ inBase y then B x y
  else if ¬ inBase x ∧ y.val ≤ 2 then x
  else if x.val ≤ 2 ∧ ¬ inBase y then y
  else if incBoth x ∧ incBoth y then 7
  else 8

def claim_1 : Prop :=
  ∃ B : Fin 9 → Fin 9 → Fin 9,
    (∀ i j : Fin 4, B (i.castLE (by decide)) (j.castLE (by decide)) = tab5 i j) ∧
    ∀ x y, tab6 x y = extend B x y

end Audit.A4985s25
