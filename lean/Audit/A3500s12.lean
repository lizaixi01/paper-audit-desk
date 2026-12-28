import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s12

noncomputable def mstar : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = (0 : Fin 2) then
      if j = (0 : Fin 2) then (2 : ℝ) / 3 else -(1 : ℝ) / 3
    else
      if j = (0 : Fin 2) then -(1 : ℝ) / 3 else (1 : ℝ) / 6

def IsPSD2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, A i j = A j i) ∧
    (∀ x : Fin 2 → ℝ, 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, x i * A i j * x j)

def claim_1 : Prop := IsPSD2 mstar

end Audit.A3500s12
