import Mathlib

set_option autoImplicit false

namespace Audit.A1994s1

def InfiniteRep (c : ℤ) : Prop :=
  Set.Infinite {p : ℚ × ℚ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ^ 2 - p.1 ^ 3 = (c : ℚ)}

def claim_1 : Prop :=
  ∀ (A B x y : ℚ) (c : ℤ),
    y ^ 2 = x ^ 3 + A * x + B →
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    A = 0 →
    B = (c : ℚ) →
    y ^ 2 - x ^ 3 = (c : ℚ) →
    y ≠ 0 →
    ∃ la nu x3 y3 : ℚ,
      la = (3 * x ^ 2 + A) / (2 * y) ∧
      nu = y - la * x ∧
      x3 = la ^ 2 - x - x ∧
      y3 = - (la * x3 + nu) ∧
      x3 = (x ^ 4 - 8 * (c : ℚ) * x) / (4 * y ^ 2) ∧
      y3 = (- x ^ 6 - 20 * (c : ℚ) * x ^ 3 + 8 * (c : ℚ) ^ 2) / (8 * y ^ 3) ∧
      ((- x ^ 6 - 20 * (c : ℚ) * x ^ 3 + 8 * (c : ℚ) ^ 2) / (8 * y ^ 3)) ^ 2 -
        ((x ^ 4 - 8 * (c : ℚ) * x) / (4 * y ^ 2)) ^ 3 = (c : ℚ) ∧
      (c ∉ ({1, -432} : Set ℤ) → x * y ≠ 0 → InfiniteRep c)

end Audit.A1994s1
