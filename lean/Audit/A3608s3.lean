import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s3

noncomputable def lambertWLower (x : ℝ) : ℝ :=
  sInf {t : ℝ | t ≤ -1 ∧ t * Real.exp t = x}

noncomputable def mdsAvgRuntime (n : ℕ) (μ k : ℝ) : ℝ :=
  (1 / k) * (1 + (1 / μ) * Real.log ((n : ℝ) / ((n : ℝ) - k)))

noncomputable def kStar (n : ℕ) (μ : ℝ) : ℝ :=
  (1 + 1 / lambertWLower (-Real.exp (-μ - 1))) * (n : ℝ)

noncomputable def gammaStar (μ : ℝ) : ℝ :=
  -lambertWLower (-Real.exp (-μ - 1)) / μ

noncomputable def tStar (n : ℕ) (μ : ℝ) : ℝ :=
  ⨅ k ∈ Set.Ioo (0 : ℝ) (n : ℝ), mdsAvgRuntime n μ k

def claim_1 : Prop :=
  ∀ (n : ℕ) (μ : ℝ), 1 ≤ n → 0 < μ →
    (∀ k : ℝ, 0 < k → k < (n : ℝ) →
      mdsAvgRuntime n μ (kStar n μ) ≤ mdsAvgRuntime n μ k) ∧
    tStar n μ = -lambertWLower (-Real.exp (-μ - 1)) / (μ * (n : ℝ)) ∧
    tStar n μ = gammaStar μ / (n : ℝ)

end Audit.A3608s3
