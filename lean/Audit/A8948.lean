import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8948

def claim_1 : Prop := ∀ (C : ℝ × ℝ → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
  (C (a₁, b₁) + C (a₂, b₂) - C (a₁ + a₂, b₁ + b₂)) +
    (C (a₁ + a₂, b₁ + b₂) + C (a₃, b₃) - C (a₁ + a₂ + a₃, b₁ + b₂ + b₃)) =
  (C (a₂, b₂) + C (a₃, b₃) - C (a₂ + a₃, b₂ + b₃)) +
    (C (a₁, b₁) + C (a₂ + a₃, b₂ + b₃) - C (a₁ + a₂ + a₃, b₁ + b₂ + b₃))

end Audit.A8948
