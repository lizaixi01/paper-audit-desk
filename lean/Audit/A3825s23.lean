import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s23

noncomputable def gEntropy (x : ℝ) : ℝ :=
  (x + 1) * Real.logb 2 (x + 1) - x * Real.logb 2 x

noncomputable def gaussianOutputEnergy (S N k : ℝ) : ℝ :=
  if k ≤ 1 then k ^ 2 * S + N else k ^ 2 * S + N + k ^ 2 - 1

noncomputable def gaussianD (S N k : ℝ) : ℝ :=
  Real.sqrt ((S + gaussianOutputEnergy S N k + 1) ^ 2 - 4 * k ^ 2 * S * (S + 1))

noncomputable def gaussianCE (S N k : ℝ) : ℝ :=
  gEntropy S + gEntropy (gaussianOutputEnergy S N k)
    - gEntropy ((gaussianD S N k + gaussianOutputEnergy S N k - S - 1) / 2)
    - gEntropy ((gaussianD S N k - gaussianOutputEnergy S N k + S - 1) / 2)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (S N k : ℝ), 0 ≤ S → 1 < N → 0 < k → k ≤ 1 →
    Real.logb 2 (1 + S / (N / k ^ 2 + 1)) ≤ gaussianCE S N k ∧
    gaussianCE S N k ≤ Real.logb 2 (1 + k ^ 2 * (S + 1) / (N - 1))

end Audit.A3825s23
