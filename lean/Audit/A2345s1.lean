import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2345s1

open MeasureTheory intervalIntegral

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ) (a b q : ℝ), Set.OrdConnected I →
    a ∈ interior I → b ∈ interior I → a < b → 1 < q →
    DifferentiableOn ℝ f (interior I) → IntervalIntegrable f volume a b →
    (f a + f b) / 2 - (1 / (b - a)) * (∫ x in a..b, f x) =
      ((b - a) / 2) * (∫ t in (0 : ℝ)..1, (1 - 2 * t) * f (t * a + (1 - t) * b))

end Audit.A2345s1
