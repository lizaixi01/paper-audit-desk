import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s3

def claim_1 : Prop :=
  ∀ (f g : ℝ → ℝ) (R : ℝ),
    Monotone f →
    0 < R →
    (∀ x : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Ioi x)) (nhds (g x))) →
    (⨆ t : {t : ℝ // 0 ≤ t}, g t.val - R * t.val) = (⨆ t : {t : ℝ // 0 ≤ t}, f t.val - R * t.val)

end Audit.A3892s3
