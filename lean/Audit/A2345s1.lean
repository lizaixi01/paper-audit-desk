import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2345s1

def claim_1 : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ) (a b q : ℝ),
    DifferentiableOn ℝ f (interior I) →
    a ∈ interior I →
    b ∈ interior I →
    a < b →
    q > 1 →
    IntervalIntegrable f MeasureTheory.volume a b →
    (f a + f b) / 2 - (1 / (b - a)) * (∫ x in a..b, f x) =
      ((b - a) / 2) * (∫ t in (0 : ℝ)..1, (1 - 2 * t) * f (t * a + (1 - t) * b))

end Audit.A2345s1
