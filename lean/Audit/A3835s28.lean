import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s28

noncomputable def P (n k x : ℝ) : ℝ :=
  x * (x - (k - (k + 1) / (n - 1))) - (k + 1) ^ 2 / (n - 1)

noncomputable def c (n k : ℝ) : ℝ :=
  k + (k + 4) / (n * (k + 3))

noncomputable def claim_1 : Prop :=
  ∀ n k : ℝ, 4 ≤ n → 1 ≤ k → k ≤ n - 2 →
    P n k (c n k) =
      (k + (k + 4) / (n * (k + 3))) *
        (k + (k + 4) / (n * (k + 3)) - (k - (k + 1) / (n - 1))) -
        (k + 1) ^ 2 / (n - 1) ∧
    P n k (c n k) =
      k * (k + 4) / (n * (k + 3)) +
        (1 / n ^ 2) * ((k + 4) / (k + 3)) ^ 2 +
        ((k + 4) / (n * (k + 3))) * ((k + 1) / (n - 1)) -
        (k + 1) / (n - 1) ∧
    P n k (c n k) =
      -(3 / (n * (k + 3))) +
        (1 / n ^ 2) * ((k + 4) / (k + 3)) ^ 2 +
        (k + 1) / (n * (n - 1) * (k + 3)) ∧
    P n k (c n k) =
      (1 / (n ^ 2 * (k + 3))) *
        (-3 * n + 2 * k + 6 + 1 / (k + 3) + (k + 1) / (n - 1)) ∧
    P n k (c n k) ≤
      (1 / (n ^ 2 * (k + 3))) *
        (-3 * n + 2 * (n - 2) + 6 + 1 / 4 + 1) ∧
    (1 / (n ^ 2 * (k + 3))) *
        (-3 * n + 2 * (n - 2) + 6 + 1 / 4 + 1) < 0

end Audit.A3835s28
