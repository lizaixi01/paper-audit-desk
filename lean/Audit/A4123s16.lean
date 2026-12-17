import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s16

open scoped Classical

/-- Theorem 4.2 of arXiv:2009.09396v2 (p. 9, Wang and Zhang):
Let n ≥ 4, k, l ≥ 2, 1 ≤ q < min{k, l}, n > k + l - q, (n, q) ≠ (k + l, 1), and
binom(n, k) ≤ binom(n, l). Then for any non-empty cross-q-intersecting families
A ⊆ ([n] choose k) and B ⊆ ([n] choose l),
|A| + |B| ≤ binom(n, k) - ∑_{i=0}^{q-1} binom(k, i) binom(n - k, l - i) + 1. -/
def claim_1 : Prop :=
  ∀ (n k l q : ℕ), 4 ≤ n → 2 ≤ k → 2 ≤ l → 1 ≤ q → q < min k l →
    k + l - q < n → ¬ (n = k + l ∧ q = 1) → Nat.choose n k ≤ Nat.choose n l →
    ∀ (A B : Finset (Finset (Fin n))),
      A ⊆ Finset.powersetCard k (Finset.univ : Finset (Fin n)) →
      B ⊆ Finset.powersetCard l (Finset.univ : Finset (Fin n)) →
      A.Nonempty → B.Nonempty →
      (∀ X ∈ A, ∀ Y ∈ B, q ≤ (X ∩ Y).card) →
      (A.card : ℤ) + (B.card : ℤ) ≤
        (Nat.choose n k : ℤ) -
          (∑ i ∈ Finset.range q, ((Nat.choose k i * Nat.choose (n - k) (l - i) : ℕ) : ℤ)) + 1

end Audit.A4123s16
