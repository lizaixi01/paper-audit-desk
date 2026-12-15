import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s3

open Set

def RightLimitOnNonnegative (f fPlus : ℝ → ℝ) : Prop :=
  MonotoneOn f (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      f t ≤ fPlus t ∧
      ∀ ε : ℝ, 0 < ε → fPlus t ≤ f (t + ε)

def claim_1 : Prop :=
  ∀ (f fPlus : ℝ → ℝ) (R : ℝ),
    RightLimitOnNonnegative f fPlus → 0 < R →
      sSup ((fun t : ℝ => fPlus t - R * t) '' Ici 0) =
        sSup ((fun t : ℝ => f t - R * t) '' Ici 0)

end Audit.A3892s3
