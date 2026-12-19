import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s22

-- Table 4 in order 0 f e c q rho s t m d 1. The vertex k in Fig 1.2 is s here.
def tab : Fin 11 → Fin 11 → Fin 11 :=
  ![![0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10],
    ![0, 1, 1, 3, 4, 5, 6, 7, 8, 9, 10],
    ![0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    ![3, 3, 3, 3, 4, 5, 10, 10, 10, 10, 10],
    ![4, 4, 4, 4, 4, 5, 10, 10, 10, 10, 10],
    ![5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10],
    ![6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10],
    ![7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10],
    ![8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10],
    ![9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10],
    ![10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]]

def below (x y : Fin 11) : Prop :=
  y ∈ (![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    [1, 2, 3, 4, 5, 6, 8, 9, 10],
    [2, 3, 5, 6, 9, 10],
    [3, 5, 9, 10],
    [4, 5, 9, 10],
    [5, 9, 10],
    [6, 9, 10],
    [7, 10],
    [8, 10],
    [9, 10],
    [10]] : Fin 11 → List (Fin 11)) x

def claim_1 : Prop :=
  (∀ x y, tab x y = tab y x) ∧
  (∀ x y z, tab (tab x y) z = tab x (tab y z)) ∧
  (∀ x y z, below x y → below (tab x z) (tab y z) ∧ below (tab z x) (tab z y)) ∧
  (∀ x, tab 2 x = x ∧ tab x 2 = x)

end Audit.A4985s22
