import Mathlib.Data.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s2

-- Combinations use increasing indices. The subsets may intersect or be empty.
def claim_1 : Prop :=
  ∀ (S : Type) [Nonempty S] (n : ℕ) (C : Fin n → Set S) (G : S → S → S),
  (∀ x y, G x y = G y x) →
  let member := fun x => ∃ i, x ∈ C i
  let assoc := fun x y z => G x (G y z) = G (G x y) z
  (∀ x y z, member x → member y → member z → assoc x y z) ↔
    (∀ i j k, i < j → j < k → ∀ x ∈ C i, ∀ y ∈ C j, ∀ z ∈ C k,
      assoc x y z ∧ G (G x y) z = G y (G x z)) ∧
    (∀ i j, i < j → ∀ x ∈ C i, ∀ y ∈ C i, ∀ z ∈ C j, assoc x y z) ∧
    (∀ i j, i < j → ∀ x ∈ C i, ∀ y ∈ C j, ∀ z ∈ C j, assoc x y z) ∧
    (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ∀ z ∈ C i, assoc x y z)

end Audit.A4985s2
