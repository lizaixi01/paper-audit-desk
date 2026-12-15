import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s32

noncomputable def quotientB (n k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, (k - 1) / (n - 1); k - 1, k - (k - 1) / (n - 1)]

noncomputable def paperP (n k : ℝ) : Polynomial ℝ := (quotientB n k).charpoly

noncomputable def paperC (n k : ℝ) : ℝ := k - (k + 1) / (n * (k + 2))

def claim_1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
    Polynomial.eval (paperC (n : ℝ) (k : ℝ)) (paperP (n : ℝ) (k : ℝ)) =
      ((k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) * ((k : ℝ) + 2))) *
        ((k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) * ((k : ℝ) + 2)) -
          ((k : ℝ) - ((k : ℝ) - 1) / ((n : ℝ) - 1))) -
        ((k : ℝ) - 1) ^ 2 / ((n : ℝ) - 1) ∧
    Polynomial.eval (paperC (n : ℝ) (k : ℝ)) (paperP (n : ℝ) (k : ℝ)) =
      -((k : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) * ((k : ℝ) + 2)) +
        (1 / (n : ℝ) ^ 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 +
        ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) * ((k : ℝ) + 2)) +
        ((k : ℝ) - 1) / (n : ℝ) ∧
    Polynomial.eval (paperC (n : ℝ) (k : ℝ)) (paperP (n : ℝ) (k : ℝ)) =
      -2 / ((n : ℝ) * ((k : ℝ) + 2)) +
        (1 / (n : ℝ) ^ 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 +
        ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) * ((k : ℝ) + 2))

end Audit.A3835s32
