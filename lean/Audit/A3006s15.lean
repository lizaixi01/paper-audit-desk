import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s15

def h1 (n k : ℕ) : ℕ := k.choose 2 + k * (n - k)

def eK (n : ℕ) : ℕ := n.choose 2

def eB (n k b : ℕ) : ℕ :=
  k.choose 2 + (b - k + 1).choose 2 +
    k * (n - k) + (b - k + 1) * (n - (b - k + 1))

def eT (n : ℕ) : ℕ := n ^ 2 / 4

def claim_1 : Prop :=
  ∀ a b k : ℕ, 2 ≤ k →
    eT a + h1 b k ≤ eT (a + b - 1) →
    eT a + eK b ≤ eT (a + b - 1) →
    (a = 3 * k - 1 ∨ a = 3 * k) →
    (b = 3 * k - 1 ∨ b = 3 * k) →
    h1 a k + h1 b k ≤ eT (a + b - 1) →
    k ≤ b → b ≤ 2 * k →
    h1 a k + eK b ≤ eT (a + b - 1) →
    2 ≤ b → b ≤ k →
    h1 a k + eK b < eB (a + b - 1) (2 * k) (a + b - 2 * k)

end Audit.A3006s15
