import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s5

-- generalized binomial coefficient: coefficient of x^k in (1-x)^m is
-- (-1)^k * gbinom m k, valid for all integers m
def gbinom (m k : ℤ) : ℚ :=
  if k < 0 then 0
  else if 0 ≤ m then (m.toNat.choose k.toNat : ℚ)
  else (-1) ^ k.toNat * (((-m + k - 1).toNat.choose k.toNat) : ℚ)

-- coefficient of x^0 in the Laurent expansion of P(x) / ((1-x)^(A+1) x^A)
def ctLeft (A : ℤ) (p : ℤ →₀ ℚ) : ℚ :=
  ∑ b ∈ p.support, p b * (gbinom (-A - 1) (A - b) * (-1) ^ (A - b).toNat)

-- coefficient of x^0 in the Laurent expansion of P(1-x) / ((1-x)^(A+1) x^A)
def ctRight (A : ℤ) (p : ℤ →₀ ℚ) : ℚ :=
  (-1) ^ A.toNat * ∑ b ∈ p.support, p b * gbinom (b - A - 1) A

def claim_1 : Prop :=
  ∀ (A : ℕ) (p : ℤ →₀ ℚ), (∀ b ∈ p.support, b ≤ 2 * (A : ℤ)) →
    ctLeft A p = ctRight A p

end Audit.A3004s5
