import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2345s1

def claim_1 : Prop :=
  ∀ (s : Set ℝ) (f : ℝ → ℝ) (a b q : ℝ),
  IsOpen s →
  DifferentiableOn ℝ f s →
  a ∈ s →
  b ∈ s →
  a < b →
  q > 1 →
  IntervalIntegrable f MeasureTheory.volume a b →
  (f a + f b) / 2 - (1 / (b - a)) * ∫ x in a..b, f x =
  (b - a) / 2 * ∫ t in (0)..(1), (1 - 2 * t) * f (t * a + (1 - t) * b)

end Audit.A2345s1
