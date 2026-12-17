import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4637s2

/-- Sum of the positive divisors of n. -/
def sumDiv (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- t-free: no t-th power of a prime divides n. -/
def tFree (t n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ (p ^ t ∣ n)

/-- Theorem 1.2: Robin's inequality (1.3) holds for every 21-free n with n ≥ 5041. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → tFree 21 n → 5041 ≤ n →
    (sumDiv n : ℝ) / (n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))

end Audit.A4637s2
