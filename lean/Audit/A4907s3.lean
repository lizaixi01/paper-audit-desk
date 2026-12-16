import Mathlib.Data.Set.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s3

-- Associativity with the three arguments restricted to specified subsets of S.
def assocOnThree {S : Type} (H : S → S → S) (A B C : Set S) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, H x (H y z) = H (H x y) z

-- Proposition 2.3. Enumerate each combination once, in increasing index order.
def claim_1 : Prop :=
  ∀ (S : Type) (H : S → S → S) (n : Nat) (A : Fin n → Set S),
    (∀ x y, H x y = H y x) →
    let U : Set S := {x | ∃ i : Fin n, x ∈ A i}
    assocOnThree H U U U ↔
      (∀ i j k : Fin n, i < j → j < k →
        ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k,
          H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)) ∧
      (∀ i j : Fin n, i < j → assocOnThree H (A i) (A i) (A j)) ∧
      (∀ i j : Fin n, i < j → assocOnThree H (A i) (A j) (A j)) ∧
      (∀ i : Fin n, assocOnThree H (A i) (A i) (A i))

end Audit.A4907s3
