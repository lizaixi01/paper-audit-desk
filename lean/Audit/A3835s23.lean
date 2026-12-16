import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s23

def claim_1 : Prop :=
  let firstBound : Prop :=
    ∀ n delta k : ℕ,
      4 ≤ n →
      k ≤ n →
      delta ≤ n - 1 →
      delta ≤ n - 3 →
      (k = 2 ∨ n - k = 2) →
        delta * n + k ≤ delta * n + (n - 2 : ℕ) ∧
        delta * n + k ≤ n ^ 2 - 2 * n - 2
  let secondBound : Prop :=
    ∀ n delta k : ℕ,
      6 ≤ n →
      3 ≤ k →
      3 ≤ n - k →
      delta ≤ n - 2 →
        delta * n + k ≤ delta * n + (n - 3 : ℕ) ∧
        delta * n + k ≤ (n - 2) * n + (n - 3 : ℕ)
  firstBound ∧ secondBound

end Audit.A3835s23
