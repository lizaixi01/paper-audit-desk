import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s3

def claim_1 : Prop :=
  ∀ (f fPlus : ℝ → ℝ) (R : ℝ),
    Monotone f →
    (∀ t : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ,
        t ≤ s → s < t + δ → |f s - fPlus t| < ε) →
    0 < R →
    (⨆ t : {t : ℝ // 0 ≤ t}, (fPlus t - R * t : ℝ) : EReal) =
      (⨆ t : {t : ℝ // 0 ≤ t}, (f t - R * t : ℝ) : EReal)

end Audit.A3892s3
