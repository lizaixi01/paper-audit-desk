import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s4

def claim_1 : Prop :=
  ∀ (N l : ℕ), 1 ≤ N → 1 ≤ l → l ≤ N →
    ∃ (xi xip b bp eta etap zeta : ℕ → ℝ),
      (∀ k, l ≤ k → k ≤ N → 0 < xi k) ∧
      (∀ k, l ≤ k → k ≤ N → 0 < xip k) ∧
      (∀ k, l ≤ k → k ≤ N → 0 < b k) ∧
      (∀ k, l ≤ k → k ≤ N → 0 < eta k) ∧
      (∀ k, l ≤ k → k ≤ N → 0 < etap k) ∧
      (∀ k, l ≤ k → k ≤ N → 0 < zeta k) ∧
      zeta l = b l ∧
      (∀ k, l < k → k ≤ N →
        eta k = xi k / xi (k - 1) ∧
        etap k = xip k / xip (k - 1) ∧
        zeta k = xip k / xi k ∧
        etap k = b k * (1 + eta k / zeta (k - 1)) ∧
        zeta k = b k * (1 + zeta (k - 1) / eta k) ∧
        bp k = (1 / zeta (k - 1) + 1 / eta k)⁻¹)

end Audit.A3546s4
