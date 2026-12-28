import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s42

open scoped BigOperators

noncomputable def llaWeight (d : ℕ) (penalty : Fin d → ℝ → ℝ)
    (betaHat : Fin d → ℝ) (j : Fin d) : ℝ :=
  |deriv (penalty j) (|betaHat j|)|

noncomputable def llaObjective (n d : ℕ) (Y : Fin n → ℝ)
    (X : Fin n → Fin d → ℝ) (penalty : Fin d → ℝ → ℝ)
    (betaHat : Fin d → ℝ) (β : Fin d → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) *
      ∑ i : Fin n, (Y i - ∑ j : Fin d, X i j * β j) ^ 2
    + ∑ j : Fin d, llaWeight d penalty betaHat j * |β j|

def claim_1 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (Y : Fin n → ℝ) (X : Fin n → Fin d → ℝ)
    (penalty : Fin d → ℝ → ℝ) (betaHat : Fin d → ℝ),
      ∀ (β γ : Fin d → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
        llaObjective n d Y X penalty betaHat (t • β + (1 - t) • γ)
          ≤ t * llaObjective n d Y X penalty betaHat β
            + (1 - t) * llaObjective n d Y X penalty betaHat γ

end Audit.A10236s42
