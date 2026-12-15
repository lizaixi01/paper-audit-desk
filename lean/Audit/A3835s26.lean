import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s26

def claim_1 : Prop :=
  ∀ (n k : ℕ), n ≥ 4 → k ≤ n - 2 →
    let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      if i = 0 ∧ j = 0 then 0
      else if i = 0 ∧ j = 1 then ((k : ℝ) + 1) / ((n : ℝ) - 1)
      else if i = 1 ∧ j = 0 then (k : ℝ) + 1
      else (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)
    let c : ℝ := (k : ℝ) + ((k : ℝ) + 4) / ((n : ℝ) * ((k : ℝ) + 3))
    (Matrix.charpoly B).eval c < 0

end Audit.A3835s26
