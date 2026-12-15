import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s7

noncomputable def cSpecCount (K : Type) [Field K] [Fintype K] (c : K) (d i : ℕ) : ℕ :=
  Set.ncard {b : K | Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b} = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
    (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
    ∀ (K : Type) [Field K] [Fintype K] [CharP K p], Fintype.card K = p ^ n →
    ∀ (c : K), c ^ 2 = -1 →
    Even n → (p % 8 = 3 ∨ p % 8 = 7) →
    (cSpecCount K c ((p ^ n + 1) / 2) 0 : ℚ)
        = ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
    (cSpecCount K c ((p ^ n + 1) / 2) 1 : ℚ)
        = (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) / 4 ∧
    (cSpecCount K c ((p ^ n + 1) / 2) 2 : ℚ)
        = ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
    ∀ i : ℕ, 3 ≤ i → cSpecCount K c ((p ^ n + 1) / 2) i = 0

end Audit.A3774s7
