import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8943

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : Type) [Fintype α] (w : α → Matrix (Fin n) (Fin n) ℂ),
    (∀ i₁ j₁ i₂ j₂,
      (∑ a, star (w a i₁ j₁) * w a i₂ j₂) =
        (if i₁ = i₂ ∧ i₂ = j₂ then (1 : ℂ) else 0)) →
    (∑ a, Matrix.conjTranspose (w a) * (w a)) = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

end Audit.A8943
