import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1747s1

def g₂ (n : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 n,
    (2 + ∑ k ∈ Finset.Icc 1 (3 * s - 2), 2 * k
       + ∑ k ∈ Finset.Icc 1 (3 * n + 2 - 3 * s), 2 * k)

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → g₂ n = 2 * n * (1 + 3 * n + 3 * n ^ 2)

end Audit.A1747s1
