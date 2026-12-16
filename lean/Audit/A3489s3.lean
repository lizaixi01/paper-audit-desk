import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s3

def autocorrelation (s : ℕ → ℤ) (N k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : ℕ → ℤ), 1 ≤ n →
    (∀ i ∈ Finset.Icc 1 (2 * n - 1), s i = 1 ∨ s i = -1) →
    (∀ ℓ ∈ Finset.Icc 1 (n - 1), s (n + ℓ) = (-1 : ℤ) ^ ℓ * s (n - ℓ)) →
    ∀ k ∈ Finset.Icc 0 (2 * n - 1 - 1), Odd k → autocorrelation s (2 * n - 1) k = 0

end Audit.A3489s3
