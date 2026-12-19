import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s23

-- Fig 1.3 in order 0 q e rho s t m d 1. Table 5 has labels 0 q e rho.
def below (x y : Fin 9) : Prop :=
  y ∈ (![ [0,1,2,3,4,5,6,7,8], [1,2,3,7,8], [2,3,7,8], [3,7,8],
    [4,5,3,7,8], [5,7,8], [6,7,8], [7,8], [8] ] : Fin 9 → List (Fin 9)) x

def claim_1 : Prop :=
  ∀ x : Fin 9, (below 0 x ∧ below x 3) ↔ x ∈ ([0,1,2,3] : List (Fin 9))

end Audit.A4985s23
