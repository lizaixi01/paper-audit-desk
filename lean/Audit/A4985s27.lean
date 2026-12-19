import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s27

-- Row and column order in Table 8: 0, f, e, c, rho, q, t, m, d, 1.
def below (x y : Fin 10) : Prop :=
  x = y ∨ x = 0 ∨ y = 9 ∨
  (x = 1 ∧ y ∈ ({2,3,4,5,7,8} : Finset _)) ∨
  (x = 2 ∧ y ∈ ({3,4,5,8} : Finset _)) ∨
  ((x = 3 ∨ x = 7) ∧ (y = 4 ∨ y = 8)) ∨
  ((x = 4 ∨ x = 5) ∧ y = 8)

def labels : Finset (Fin 10) := {0,1,2,3,4}

def claim_1 : Prop :=
  ∀ x : Fin 10, x ∈ labels ↔ below 0 x ∧ below x 4

end Audit.A4985s27
