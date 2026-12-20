import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s1

-- Theorem 1.1. Relabel the n points by 0,...,n-1.
def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → 2 * k ≤ n →
  ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    F.card ≤ Nat.choose (n - 1) (k - 1)

end Audit.A4123s1
