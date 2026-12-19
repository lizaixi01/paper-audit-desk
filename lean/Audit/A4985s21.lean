import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s21

-- Table 3 and Fig 1.2 in order 0 f e c q rho.
def tab : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 0, 0, 3, 4, 5],
    ![0, 1, 1, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5],
    ![3, 3, 3, 3, 4, 5],
    ![4, 4, 4, 4, 4, 5],
    ![5, 5, 5, 5, 5, 5]]

def below (x y : Fin 6) : Prop :=
  y ∈ (![[0, 1, 2, 3, 4, 5],
    [1, 2, 3, 4, 5],
    [2, 3, 5],
    [3, 5],
    [4, 5],
    [5]] : Fin 6 → List (Fin 6)) x

def claim_1 : Prop :=
  (∀ x y, tab x y = tab y x) ∧
  (∀ x y z, tab (tab x y) z = tab x (tab y z)) ∧
  (∀ x y z, below x y → below (tab x z) (tab y z) ∧ below (tab z x) (tab z y)) ∧
  (∀ x, tab 2 x = x ∧ tab x 2 = x)

end Audit.A4985s21
