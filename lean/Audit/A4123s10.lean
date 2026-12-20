import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s10

-- Problem 4.3, affirmative reading. Fin t indexes the families from zero.
def claim_1 : Prop :=
  ∀ (n t : ℕ) (ht : 2 ≤ t) (k : Fin t → ℕ)
    (A : Fin t → Finset (Finset (Fin n))),
    let first : Fin t := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) ht⟩
    let second : Fin t := ⟨1, ht⟩
    let last : Fin t := ⟨t - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) ht)
      Nat.one_pos⟩
    (∀ i, (A i).Nonempty) →
    (∀ i, ∀ X ∈ A i, X.card = k i) →
    (∀ i j, i ≠ j → ∀ X ∈ A i, ∀ Y ∈ A j, (X ∩ Y).Nonempty) →
    (∀ i j, i ≤ j → k j ≤ k i) →
    k first + k second ≤ n →
    (∑ i, (A i).card) ≤
      max (n.choose (k first) - (n - k last).choose (k first) +
        ∑ i ∈ Finset.univ.erase first, (n - k last).choose (k i - k last))
        (∑ i, (n - 1).choose (k i - 1))

end Audit.A4123s10
