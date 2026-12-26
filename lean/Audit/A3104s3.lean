import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s3

def paper_prime_power (q : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r

def paper_eaqecc (q n k d c : ℕ) : Prop :=
  paper_prime_power q ∧ 0 < n ∧ 0 < k ∧ k ≤ n ∧ 0 < d ∧ 0 ≤ c

def claim_1 : Prop :=
  ∀ (q n k d c : ℕ),
    paper_eaqecc q n k d c →
    (0 ≤ c ∧ c ≤ n - 1) →
    n + c - k ≥ 2 * (d - 1)

end Audit.A3104s3
