import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s15

def barMu (mu Lminus : ℝ) : ℝ :=
  mu - Lminus

noncomputable def rho (mu L Lminus gamma B : ℝ) (K : ℕ) : ℝ :=
  (1 / mu
    - gamma * B / mu
    - B * (1 + gamma) * Real.sqrt 2 /
        (barMu mu Lminus * Real.sqrt (K : ℝ))
    - L * B * (1 + gamma) / (barMu mu Lminus * mu)
    - L * (1 + gamma) ^ 2 * B ^ 2 / (2 * (barMu mu Lminus) ^ 2)
    - (L * B ^ 2 * (1 + gamma) ^ 2 /
        ((barMu mu Lminus) ^ 2 * (K : ℝ))) *
        (2 * Real.sqrt (2 * (K : ℝ)) + 2))

def claim_1 : Prop :=
  ∀ (mu L Lminus gamma B : ℝ) (K : ℕ),
    0 < mu →
    0 < L →
    0 < Lminus →
    0 < barMu mu Lminus →
    0 ≤ gamma →
    gamma ≤ 1 →
    1 ≤ B →
    0 < K →
    rho mu L Lminus gamma B K > 0 →
      gamma * B < 1 ∧ B / Real.sqrt (K : ℝ) < 1

end Audit.A3728s15
