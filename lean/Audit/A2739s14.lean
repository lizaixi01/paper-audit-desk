import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2739s14

def claim_1 : Prop :=
  ∀ (K : Type) [RCLike K] (a A : K) (x y : ℕ → K),
    Summable (fun i => ‖x i‖ ^ 2) →
    Summable (fun i => ‖y i‖ ^ 2) →
    0 ≤ ∑' i, RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) →
    0 ≤ (∑' i, ‖x i‖ ^ 2) * (∑' i, ‖y i‖ ^ 2) - ‖∑' i, x i * star (y i)‖ ^ 2 ∧
    (∑' i, ‖x i‖ ^ 2) * (∑' i, ‖y i‖ ^ 2) - ‖∑' i, x i * star (y i)‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (∑' i, ‖y i‖ ^ 2) ^ 2

end Audit.A2739s14
