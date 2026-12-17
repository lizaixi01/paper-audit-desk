import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4061s52

private noncomputable def fitScore {n : ℕ}
    (y prediction : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ‖y - prediction‖ ^ 2 / ‖y‖ ^ 2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y previous ordinary u : EuclideanSpace ℝ (Fin n)) (γ γOLS : ℝ),
    y ≠ 0 → previous ∈ A → ordinary ∈ A → u ∈ A → ‖u‖ = 1 →
    (∀ v ∈ A, inner ℝ (y - ordinary) v = 0) →
    0 < γ → γ ≤ γOLS → ordinary = previous + γOLS • u →
    let current := previous + γ • u
    let ratio := γ / γOLS
    fitScore y ordinary - fitScore y current =
      (1 - ratio ^ 2) / (ratio * (2 - ratio)) *
        (fitScore y current - fitScore y previous)

end Audit.A4061s52
