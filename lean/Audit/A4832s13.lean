import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s13

/-- Lemma 3.3, quantifying the two extreme prime divisors explicitly. -/
def claim_1 : Prop :=
  ∀ n p q : ℕ, 1 < n → p.Prime → p ∣ n → q.Prime → q ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → q ≤ r ∧ r ≤ p) →
    ((q : ℝ) - 1) / p ≤ (n.totient : ℝ) / n

end Audit.A4832s13
