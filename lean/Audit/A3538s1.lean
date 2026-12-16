import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s1

-- Digit reversal in base 10: if n = (a_{L-1} ... a_1 a_0)_10 then r(n) = (a_0 a_1 ... a_{L-1})_10.
def r10 (n : ℕ) : ℕ :=
  (Nat.digits 10 n).foldl (fun acc d => acc * 10 + d) 0

-- ι(α) = α if α > 1, else 0.
def iota (α : ℕ) : ℕ := if α > 1 then α else 0

-- The additive arithmetic function v : ℕ → ℤ, defined on prime powers by
-- v(p^α) = p + ι(α), and extended multiplicatively.
noncomputable def vfun (n : ℕ) : ℤ :=
  (n.factorization.support : Finset ℕ).sum
    (fun p => (p : ℤ) + (iota (n.factorization p) : ℤ))

-- n is a v-palindrome (in base 10) if n ≥ 1, 10 ∤ n, n ≠ r(n), and v(n) = v(r(n)).
def IsVPalindrome (n : ℕ) : Prop :=
  n ≥ 1 ∧ ¬ (10 ∣ n) ∧ n ≠ r10 n ∧ vfun n = vfun (r10 n)

def claim_1 : Prop :=
  ∀ n : ℕ,
    (Nat.Prime n ∧ IsVPalindrome n)
      ↔ ∃ m : ℕ, m ≥ 4 ∧ n = 5 * 10 ^ m - 1
          ∧ Nat.Prime (5 * 10 ^ m - 1)
          ∧ Nat.Prime (5 * 10 ^ m - 3)

end Audit.A3538s1
