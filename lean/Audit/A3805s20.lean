import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s20

def claim_1 : Prop :=
  ∀ c1 c2 u v w : ℝ,
    0 < c1 → 0 < c2 → 1 ≤ u → 1 < v → u ≤ w → v ≤ w →
      let a : ℝ := Real.rpow (c1 + 1) (v - 1);
      let b : ℝ := Real.rpow (c2 + 1) u - 1;
      let d : ℝ := c1 + 1;
      (a + b) * Real.log (a * d) * Real.log (a + b) +
          (a * d - a) * Real.log (a * d) * Real.log a <
        (a * d + b) * Real.log (a * d + b) * Real.log a +
          (1 + b) * Real.log (1 + b) * Real.log d

end Audit.A3805s20
