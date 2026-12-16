import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4454s1

-- The (unreduced) integer polynomial appearing in the paper.
def F (μ x : ℤ) : ℤ := μ * x * (x + 1)

-- F^{μ mod 3} and F^{(μ mod 3) * 3^t}.
def claim_1 : Prop :=
  ∀ (n μ : ℕ) (x : ℤ) (w t : ℕ),
    0 < n →
    (3 : ℤ) ^ n ∣ x →
    2 ≤ w → 1 ≤ t →
    μ % 3 = 1 ∨ μ % 3 = 2 →
    (3 : ℤ) ^ w ∣ ((F μ)^[μ % 3] x) - x →
    ¬ (3 : ℤ) ^ (w + 1) ∣ ((F μ)^[μ % 3] x) - x →
    (3 : ℤ) ^ (w + t) ∣ ((F μ)^[((μ % 3) * 3 ^ t)] x) - x ∧
    ¬ (3 : ℤ) ^ (w + t + 1) ∣ ((F μ)^[((μ % 3) * 3 ^ t)] x) - x

end Audit.A4454s1
