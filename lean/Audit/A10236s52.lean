import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s52

def claim_1 : Prop :=
  ∃ T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ),
    ∀ w₁ w₂ w₃ : ℝ,
      T (w₁, w₂, w₃) = (w₁, w₂ - w₁, w₃ - w₂)

end Audit.A10236s52
