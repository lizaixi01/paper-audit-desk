import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5225s21

-- a m denotes W_(3m); the triangular recurrence is Theorem 1(i).
def isTriple (a : ℕ → ℤ) : Prop :=
  a 0=1 ∧ ∀ m : ℕ, 0 < m →
    a m = -(∑ j ∈ Finset.range m, ((3*m).choose (3*j):ℤ) * a j)

def claim_1 : Prop := ∀ a, isTriple a → ∀ n : ℕ,
  a (3*n+2) ≡ (-1-24-3) [ZMOD 27] ∧ (-1-24-3:ℤ) ≡ -1 [ZMOD 27]

end Audit.A5225s21
