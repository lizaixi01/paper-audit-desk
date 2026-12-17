import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s18

open scoped Classical

/-- Problem 4.5 of arXiv:2009.09396v2 (p. 10):
Let A_1 ⊆ ([n] choose k_1), ..., A_t ⊆ ([n] choose k_t) be non-empty cross-q-intersecting families
with k_1 ≥ k_2 ≥ ... ≥ k_t > q ≥ 1, n > k_1 + k_2 - q, and t ≥ 2.
Then ∑_{i=1}^t |A_i| ≤ max(binom(n, k_1) - ∑_{i=0}^{q-1} binom(k_t, i) binom(n - k_t, k_1 - i)
+ ∑_{i=2}^t binom(n - k_t, k_i - k_t), ∑_{i=1}^t binom(n - q, k_i - q)). -/
def claim_1 : Prop :=
  ∀ (n t q : ℕ), (ht : 2 ≤ t) → 1 ≤ q →
    ∀ (k : Fin t → ℕ),
      (∀ i j : Fin t, i ≤ j → k j ≤ k i) →
      q < k ⟨t - 1, by omega⟩ →
      k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - q < n →
      ∀ (A : Fin t → Finset (Finset (Fin n))),
        (∀ i : Fin t, A i ⊆ Finset.powersetCard (k i) (Finset.univ : Finset (Fin n))) →
        (∀ i : Fin t, (A i).Nonempty) →
        (∀ i j : Fin t, i ≠ j → ∀ X ∈ A i, ∀ Y ∈ A j, q ≤ (X ∩ Y).card) →
        let k1 := k ⟨0, by omega⟩
        let kt := k ⟨t - 1, by omega⟩
        (∑ i : Fin t, ((A i).card : ℤ)) ≤
          max
            ((Nat.choose n k1 : ℤ) -
              (∑ r ∈ Finset.range q, ((Nat.choose kt r * Nat.choose (n - kt) (k1 - r) : ℕ) : ℤ)) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val),
                ((Nat.choose (n - kt) (k i - kt) : ℕ) : ℤ)))
            (∑ i : Fin t, ((Nat.choose (n - q) (k i - q) : ℕ) : ℤ))

end Audit.A4123s18
