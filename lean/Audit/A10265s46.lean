import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s46

def hyperbolic_coordinates (a b c0 theta : ℝ) : Prop :=
  0 ≤ c0 ∧
    ((a ^ 2 > b ^ 2 ∧
        a = Real.sqrt c0 * Real.cosh (theta / 2) ∧
        b = Real.sqrt c0 * Real.sinh (theta / 2)) ∨
      (a ^ 2 < b ^ 2 ∧
        a = Real.sqrt c0 * Real.sinh (theta / 2) ∧
        b = Real.sqrt c0 * Real.cosh (theta / 2)))

def claim_1 : Prop :=
  ∀ a b c0 theta : ℝ, hyperbolic_coordinates a b c0 theta →
    a * b = c0 * Real.sinh theta ∧
      a ^ 2 + b ^ 2 = c0 * Real.cosh theta

end Audit.A10265s46
