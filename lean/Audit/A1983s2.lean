import Mathlib

set_option autoImplicit false

namespace Audit.A1983s2

def claim_1 : Prop :=
  ∀ (n ell t s : ℤ) (V : Type) [Fintype V] (u w : V) (v : ℤ → ℤ → V)
    (EH E : V → V → Prop),
    0 < n →
    0 < ell →
    7 ≤ ell →
    (ell : ℚ) ≤ ((n : ℚ) - 1) / 2 →
    t = ⌈((n : ℚ) - 2) / ((ell : ℚ) - 3)⌉ →
    s = n - ⌊((n : ℚ) - 2) / ((ell : ℚ) - 3)⌋ * (ell - 3) - 2 →
    (∀ x y : V, E x y → E y x) →
    (∀ x : V, ¬ E x x) →
    (∀ i j i' j' : ℤ, v i j = v i' j' → i = i' ∧ j = j') →
    (∀ x y : V, E x y ↔ EH x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) ∨
      (∃ i1 i2 j : ℤ, 1 ≤ i1 ∧ i1 ≠ i2 ∧ i2 ≤ t ∧ 1 ≤ j ∧ j ≤ s ∧
        ((x = v i1 j ∧ y = v i2 j) ∨ (x = v i2 j ∧ y = v i1 j))) ∨
      (∃ i1 i2 j : ℤ, 1 ≤ i1 ∧ i1 ≠ i2 ∧ i2 ≤ t ∧ s + 1 ≤ j ∧ j ≤ ell - 3 ∧
        ((x = v i1 j ∧ y = v i2 j) ∨ (x = v i2 j ∧ y = v i1 j)))) →
    ∀ i1 i2 j : ℤ, 1 ≤ i1 → i1 ≠ i2 → i2 ≤ t → s + 1 ≤ j → j ≤ ell - 3 →
      E (v i1 j) (v i2 j)

end Audit.A1983s2
