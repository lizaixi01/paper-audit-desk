import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s40

-- Section 2 uses closed intervals with weakly ordered endpoints.
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (n : ℕ), 0 < n →
    ∀ a b : ℕ → L, (∀ i < n, a i ≤ b i) →
    a 0 = ⊥ → b (n-1) = ⊤ → (∀ i, i+1 < n → b i = a (i+1)) →
    (∀ x : L, ∃ i < n, x ∈ Set.Icc (a i) (b i)) ∧
    (∀ i j : ℕ, i < j → j < n →
      Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) ∨ b i = a j) ∧
    ∀ x y : L, x ≤ y ↔
      (∃ i < n, x ∈ Set.Icc (a i) (b i) ∧ y ∈ Set.Icc (a i) (b i) ∧ x ≤ y) ∨
      (∃ i j : ℕ, i < j ∧ j < n ∧ x ≤ b i ∧ a j ≤ y)

end Audit.A4765s40
