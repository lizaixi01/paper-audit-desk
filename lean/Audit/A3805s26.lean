import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s26

def claim_1 : Prop :=
  ∀ (c1 c2 u v w : ℝ),
    0 ≤ c1 →
    0 ≤ c2 →
    1 ≤ u →
    1 ≤ v →
    1 ≤ w →
    u ≤ w →
    v ≤ w →
    1 < v →
    c1 * Real.rpow (1 + c1) ((w * v) / u - 1)
      + Real.rpow
          ((Real.rpow (Real.rpow (1 + c1) (v - 1) + Real.rpow (1 + c2) u - 1) ((v * w) / u)) /
            (Real.rpow (1 + c1) (v - 1) + Real.rpow (1 + c2) w - 1))
          (1 / (v - 1))
      ≤ Real.rpow
          (Real.rpow (1 + c1) v + Real.rpow (1 + c2) u - 1)
          (w / u)

end Audit.A3805s26
