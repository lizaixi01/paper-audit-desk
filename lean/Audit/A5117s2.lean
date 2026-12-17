import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s2

open scoped BigOperators

private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

def claim_1 : Prop :=
  ∀ (m p : ℕ), 2 ≤ p → p ≤ m + 1 → ∀ x : Fin m → ℂ,
    (∑ P ∈ partitionFamilies m (p - 1),
        ∏ B ∈ P, (∑ i ∈ B, x i) ^ (B.card - 1)) +
      (∑ P ∈ partitionFamilies m p,
        ∑ B ∈ P,
          (∑ i ∈ B, x i) ^ B.card *
            ∏ C ∈ P.filter (fun C => C ≠ B),
              (∑ i ∈ C, x i) ^ (C.card - 1)) =
      (Nat.choose m (p - 1) : ℂ) *
        (∑ i : Fin m, x i) ^ (m + 1 - p)

end Audit.A5117s2
