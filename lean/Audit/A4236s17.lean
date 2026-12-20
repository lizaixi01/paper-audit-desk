import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236s17

-- Substitute the negative branch (18) into (14), using (15) verbatim.
def claim_1 : Prop :=
  ∀ x₀ F₁ F₂ F₃ : ℝ, F₃ ≠ 0 →
    let Δ := F₂^2 - F₁ * F₃
    0 < Δ →
    let x₂ := (F₃*x₀ - F₂ - Real.sqrt Δ) / F₃
    F₃/2 * x₂^2 + (F₂ - F₃*x₀)*x₂ +
      (F₃/2*x₀^2 - F₂*x₀ + F₁) = 0

end Audit.A4236s17
