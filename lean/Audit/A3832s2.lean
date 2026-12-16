import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s2

noncomputable def Gufun (u : ℝ) (m : ℕ) : ℝ :=
  if Real.log u ≤ 1 - (m : ℝ) then u
  else Real.exp (((m : ℝ) - 1) * (Real.log ((m : ℝ) - 1) - Real.log (Real.log (1 / u)) - 1))

noncomputable def Gtau (τ : ℝ) (m : ℕ) : ℝ :=
  Gufun (τ / (1 - τ)) m

noncomputable def fval (N : ℕ) (T : Finset (Fin N)) (n : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (N : ℝ) ^ k * (T.card : ℝ) ^ (2 * n - k) *
    (∏ j ∈ Finset.range k, (2 * (n : ℝ) - (2 * (j : ℝ) + 1))) *
    (Gtau τ 2) ^ (k - 1) * Gtau τ (2 * n - 2 * k + 2)

def claim_1 : Prop :=
  ∀ (N : ℕ) (T : Finset (Fin N)) (n : ℕ) (τ : ℝ),
    0 < τ → τ < 1 / 2 →
    ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      fval N T n τ (k + 1) - fval N T n τ k ≥
        fval N T n τ k - fval N T n τ (k - 1)

end Audit.A3832s2
