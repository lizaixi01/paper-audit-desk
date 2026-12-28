import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s21

def claim_1 : Prop :=
  ∀ c1 c2 u v : ℝ,
    0 ≤ c1 →
    0 ≤ c2 →
    1 ≤ u →
    1 ≤ v →
    let a : ℝ := Real.rpow (1 + c1) (v - 1);
    let d : ℝ := 1 + c1;
    let b : ℝ := Real.rpow (1 + c2) u - 1;
    1 < a * d →
      (a * d + b) * Real.log ((a * d + b) / (a * d)) ≤
        (b + 1) * Real.log (b + 1)

end Audit.A3805s21
