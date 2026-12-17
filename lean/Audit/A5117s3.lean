import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s3

open scoped BigOperators

private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

def claim_1 : Prop :=
  ∀ (m p : ℕ), 1 ≤ p → p ≤ m + 1 →
    ∀ n : ℕ, 1 ≤ n → n ≤ m + 1 - p → ∀ x : Fin m → ℂ,
      (∑ P ∈ partitionFamilies m p,
        ∑ B ∈ P.filter (fun B => n ≤ B.card),
          (Nat.choose B.card n : ℂ) *
            (∑ i ∈ B, x i) ^ (B.card - n) *
            ∏ C ∈ P.filter (fun C => C ≠ B),
              (∑ i ∈ C, x i) ^ (C.card - 1)) =
        (Nat.choose m (p - 1) : ℂ) *
          (Nat.choose (m + 1 - p) n : ℂ) *
          (∑ i : Fin m, x i) ^ (m + 1 - p - n)

end Audit.A5117s3
