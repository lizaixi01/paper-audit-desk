import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s57

noncomputable def generalEnergy (nL : ℕ) (τ s : ℝ) (a : Fin (nL - 1) → ℝ) : ℝ :=
  (1 / (2 * τ)) * (s - ∏ k : Fin (nL - 1), a k) ^ 2

noncomputable def equalCoordEnergy (nL : ℕ) (τ s a : ℝ) : ℝ :=
  generalEnergy nL τ s (fun _ => a)

def claim_1 : Prop :=
  ∀ (nL : ℕ) (τ s a : ℝ), 0 < nL → 0 < τ → 0 ≤ s →
    equalCoordEnergy nL τ s a = (1 / (2 * τ)) * (s - a ^ (nL - 1))

end Audit.A10265s57
