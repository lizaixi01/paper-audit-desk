import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s15

noncomputable def reducedEnergy (τ s a b : ℝ) : ℝ :=
  (1 / (2 * τ)) * (s - a * b) ^ 2

def claim_1 : Prop :=
  ∀ (τ s a b : ℝ), 0 < τ → 0 ≤ s →
    HasDerivAt (fun x : ℝ => reducedEnergy τ s x b)
      (-(b * (s - a * b) / τ)) a ∧
    HasDerivAt (fun y : ℝ => reducedEnergy τ s a y)
      (-(a * (s - a * b) / τ)) b

end Audit.A10265s15
