import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s48

noncomputable def binomRatio (k d m : ℕ) : ℝ :=
  ((k * m - m - d).choose (k - d) : ℝ) / ((k * m - d).choose (k - d) : ℝ)

def claim_1 : Prop :=
  ∀ (k d : ℕ), 1 ≤ k → d ≤ k - 1 →
    Filter.Tendsto (fun m : ℕ ↦ binomRatio k d m) Filter.atTop
      (nhds ((1 - 1 / (k : ℝ)) ^ (k - d)))

end Audit.A3526s48
