import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s7

def paperV (n : ℕ) : ℕ :=
  n.factorization.support.sum fun p =>
    p + if 1 < n.factorization p then n.factorization p else 0

def claim_1 : Prop :=
  ∀ (p : ℕ) (α : ℕ), Nat.Prime p →
    ((α = 0 ∨ α = 1) →
      paperV (p ^ α) ≤ p ^ α ∧ p ^ α ≤ p + α) ∧
    (1 < α →
      paperV (p ^ α) = p + α ∧ p + α ≤ p ^ α)

end Audit.A3538s7
