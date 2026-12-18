import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s12

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k ℓ : ℕ, (ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) →
    Nat.ModEq (3 ^ l) (Nat.choose (9 * n) (9 * k + 3 * ℓ)) (Nat.choose (3 * n) (3 * k + ℓ))

end Audit.A3244s12
