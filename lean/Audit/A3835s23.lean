import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s23

def claim_1 : Prop :=
  ∀ n m δ k : ℤ,
    0 ≤ n →
    0 ≤ δ →
    0 ≤ k →
    k ≤ n →
    (δ ≤ n - 3 →
      2 * m = δ * n + k →
      2 * m ≤ δ * n + n - 2 ∧
      2 * m ≤ n ^ 2 - 2 * n - 2) ∧
    (3 ≤ k →
      n - k ≥ 3 →
      δ ≤ n - 2 →
      2 * m = δ * n + k →
      6 ≤ n ∧
      2 * m ≤ δ * n + n - 3 ∧
      2 * m ≤ (n - 2) * n + n - 3)

end Audit.A3835s23
