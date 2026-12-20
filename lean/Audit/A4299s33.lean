import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s33

-- Page 6, the single minimum degree case. The equality is the
-- factorization step alone, with k = Δ and δ = k - 1 ≥ 1.
def claim_1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
    let N : ℝ := n;
    let K : ℝ := k;
    -2 / (N * (K + 2)) + 1 / N^2 * ((K + 1) / (K + 2))^2 +
      (K - 1) / (N * (N - 1) * (K + 2)) =
    1 / (N^2 * (K + 2)) * (-2 * N + 2 * K + 1 + 1 / (K + 2) + (K - 1) / (N - 1))

end Audit.A4299s33
