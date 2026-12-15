import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s3

def claim_1 : Prop :=
  ∀ (μ : ℝ) (n : ℕ) (W : ℝ),
    0 < μ →
    2 ≤ n →
    W ≤ -1 →
    W * Real.exp W = -Real.exp (-μ - 1) →
    let kstar : ℝ := (1 + 1 / W) * (n : ℝ)
    let runtime : ℝ → ℝ := fun k =>
      (1 / k) * (1 + (1 / μ) * Real.log ((n : ℝ) / ((n : ℝ) - k)))
    let Tstar : ℝ :=
      sInf (runtime '' {k : ℝ | ∃ j : ℕ, j ∈ Finset.Icc 1 (n - 1) ∧ k = (j : ℝ)})
    (∀ k : ℝ,
      (∃ j : ℕ, j ∈ Finset.Icc 1 (n - 1) ∧ k = (j : ℝ)) →
      runtime kstar ≤ runtime k) ∧
    Tstar = -W / (μ * (n : ℝ))

end Audit.A3608s3
