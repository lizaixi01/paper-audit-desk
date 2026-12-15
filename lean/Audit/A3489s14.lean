import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s14

def corr (N k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s (i + 1) * s (i + 1 + k)

def claim_1 : Prop :=
  ∀ s : ℕ → ℤ,
    (∀ i : ℕ, i ≥ 1 → i ≤ 12 → s i = 1 ∨ s i = -1) →
    corr 12 3 s = 9 * s 1 * s 4 ∧
    corr 12 3 s = (s 1 * s 4 + s 4 * s 7 + s 7 * s 10)
                + (s 2 * s 5 + s 5 * s 8 + s 8 * s 11)
                + (s 3 * s 6 + s 6 * s 9 + s 9 * s 12)

end Audit.A3489s14
