import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s10

def h1 (n k : ℕ) : ℕ := k.choose 2 + k * (n - k)

def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → 4 * k ≤ n → h1 n k < n ^ 2 / 4

end Audit.A3006s10
