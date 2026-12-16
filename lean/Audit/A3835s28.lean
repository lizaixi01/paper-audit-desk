import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s28

noncomputable def quotient_matrix (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, (k + 1) / (n - 1);
     (k + 1), k - (k + 1) / (n - 1)]

noncomputable def characteristic_polynomial (n k : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 - (k - (k + 1) / (n - 1)) * x - (k + 1) ^ 2 / (n - 1)

noncomputable def c_value (n k : ℕ) : ℝ :=
  ((n * k + 1 : ℕ) : ℝ) / n + 1 / (n * (k + 3))

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ), 4 ≤ n → 1 ≤ k → k ≤ n - 2 →
    let N : ℝ := n
    let K : ℝ := k
    let c : ℝ := c_value n k
    let P : ℝ → ℝ := characteristic_polynomial n k
    P c =
      (K + (K + 4) / (N * (K + 3))) *
        (K + (K + 4) / (N * (K + 3)) - (K - (K + 1) / (N - 1))) -
        (K + 1) ^ 2 / (N - 1) ∧
    P c =
      K * (K + 4) / (N * (K + 3)) +
        (1 / N ^ 2) * ((K + 4) / (K + 3)) ^ 2 +
        ((K + 4) / (N * (K + 3))) * (K + 1) / (N - 1) -
        (K + 1) / (N - 1) ∧
    P c =
      -3 / (N * (K + 3)) +
        (1 / N ^ 2) * ((K + 4) / (K + 3)) ^ 2 +
        (K + 1) / (N * (N - 1) * (K + 3)) ∧
    P c =
      (1 / (N ^ 2 * (K + 3))) *
        (-3 * N + 2 * K + 6 + 1 / (K + 3) + (K + 1) / (N - 1)) ∧
    P c ≤
      (1 / (N ^ 2 * (K + 3))) *
        (-3 * N + 2 * (N - 2) + 6 + 1 / 4 + 1) ∧
    P c < 0

end Audit.A3835s28
