import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s13

def h1 (n k : ℕ) : ℕ := k.choose 2 + k * (n - k)

def SpecialForm (n k : ℕ) : Prop :=
  ∃ s r : ℕ, s ≥ 2 ∧ (r = k ∨ r = k + 1) ∧
    n = (s - 1) * (2 * k - 1) + r

def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → 2 * k + 1 ≤ n → n < 4 * k →
    SpecialForm n k →
      (∀ m : ℕ, 4 * k ≤ m → h1 m k < m ^ 2 / 4) →
        n = 3 * k - 1 ∨ n = 3 * k

end Audit.A3006s13
