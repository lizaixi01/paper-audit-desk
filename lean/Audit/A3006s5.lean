import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s5

def g (n k : ℕ) : ℕ :=
  (n / (2 * k - 1)) * (2 * k).choose 2 + (n % (2 * k - 1)).choose 2

def h₁ (n k : ℕ) : ℕ := k.choose 2 + k * (n - k)

def h₂ (n k : ℕ) : ℕ := (2 * k - 1).choose 2 + 2 * (n - 2 * k + 1)

def claim_1 : Prop :=
  ∀ n k : ℕ,
    2 ≤ k →
    2 * k + 1 ≤ n →
    ¬ ((n = 5 ∧ k = 2) ∨ (n = 6 ∧ k = 2)) →
    h₂ n k < g n k

end Audit.A3006s5
