import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s16

-- Theorem 4.2 (WZ). Unlike the adjacent Theorem 4.1, the displayed
-- assumptions impose no positive lower bound on q. The sum is over i < q.
-- Shift the sum to the left to avoid truncated subtraction.
def claim_1 : Prop :=
  ∀ n k l q : ℕ, 4 ≤ n → 2 ≤ k → 2 ≤ l → q < min k l →
    k + l < n + q → (n, q) ≠ (k + l, 1) → n.choose k ≤ n.choose l →
    ∀ A B : Finset (Finset (Fin n)), A.Nonempty → B.Nonempty →
      (∀ a ∈ A, a.card = k) → (∀ b ∈ B, b.card = l) →
      (∀ a ∈ A, ∀ b ∈ B, q ≤ (a ∩ b).card) →
      A.card + B.card +
        (∑ i ∈ Finset.range q, k.choose i * (n - k).choose (l - i)) ≤ n.choose k + 1

end Audit.A4123s16
