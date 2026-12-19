import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s29

-- Row and column order in Table 8: 0, f, e, c, rho, q, t, m, d, 1.
def below (x y : Fin 10) : Prop :=
  x = y ∨ x = 0 ∨ y = 9 ∨
  (x = 1 ∧ y ∈ ({2,3,4,5,7,8} : Finset _)) ∨
  (x = 2 ∧ y ∈ ({3,4,5,8} : Finset _)) ∨
  ((x = 3 ∨ x = 7) ∧ (y = 4 ∨ y = 8)) ∨
  ((x = 4 ∨ x = 5) ∧ y = 8)

def tab8 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0,0,0,3,4,5,6,7,8,9],
    ![0,1,1,3,4,5,6,7,8,9],
    ![0,5,2,3,4,5,6,7,8,9],
    ![3,3,3,3,4,9,9,9,9,9],
    ![4,4,4,4,4,9,9,9,9,9],
    ![5,5,5,9,9,9,9,9,9,9],
    ![6,6,6,9,9,9,9,9,9,9],
    ![7,7,7,9,9,9,9,9,9,9],
    ![8,8,8,9,9,9,9,9,9,9],
    ![9,9,9,9,9,9,9,9,9,9]]

def claim_1 : Prop :=
  (∀ x y, tab8 x y = tab8 y x) ∧
  (∀ x y z, tab8 (tab8 x y) z = tab8 x (tab8 y z)) ∧
  (∀ x y z, below x y → below (tab8 x z) (tab8 y z)) ∧
  (∀ x y z, below x y → below (tab8 z x) (tab8 z y)) ∧
  (∀ x, tab8 2 x = x ∧ tab8 x 2 = x)

end Audit.A4985s29
