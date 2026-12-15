import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s18

def claim_1 : Prop :=
  ∀ (n m μ : ℝ),
    4 ≤ n →
    2 * m = n ^ 2 - n - 2 →
    μ = (n - 3 + Real.sqrt (n ^ 2 + 2 * n - 7)) / 2 →
    μ - 2 * m / n =
        (Real.sqrt (n ^ 2 + 2 * n - 7) - (n + 1 - 4 / n)) / 2 ∧
    (Real.sqrt (n ^ 2 + 2 * n - 7) - (n + 1 - 4 / n)) / 2 =
        (4 * n - 8) /
          (n ^ 2 * (Real.sqrt (n ^ 2 + 2 * n - 7) + (n + 1 - 4 / n))) ∧
    (4 * n - 8) /
        (n ^ 2 * (Real.sqrt (n ^ 2 + 2 * n - 7) + (n + 1 - 4 / n))) >
      (4 * n - 8) / (n ^ 2 * (n + 1 + (n + 1 - 4 / n))) ∧
    (4 * n - 8) / (n ^ 2 * (n + 1 + (n + 1 - 4 / n))) ≥
      (2 * n - 4) / (n * (n ^ 2 + n - 2)) ∧
    (2 * n - 4) / (n * (n ^ 2 + n - 2)) ≥ 1 / (n ^ 2 + n - 2) ∧
    1 / (n ^ 2 + n - 2) = 1 / (2 * m + 2 * n)

end Audit.A3835s18
