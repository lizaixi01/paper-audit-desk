import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s15

def jamieDef (k l : ℕ) (r : ℕ → ℕ) (x : ℕ → ℚ) : ℚ :=
  (∏ j ∈ Finset.Icc 1 l, (1 - x (r j))) -
    (∏ i ∈ Finset.Icc 1 k, (1 - x i)) *
      (∏ j ∈ Finset.Icc 1 l, ∏ i ∈ Finset.Icc (r (j - 1) + 2) (r j), x i)

def claim_1 : Prop :=
  ∀ (k l : ℕ) (r : ℕ → ℕ),
    1 ≤ k →
    1 ≤ l →
    r 0 = 0 →
    r l = k →
    (∀ j : ℕ, 1 ≤ j → j ≤ l → r (j - 1) < r j) →
    ∃ POL : ℕ → (ℕ → ℚ) → ℚ,
      (∀ (p : ℕ) (x y : ℕ → ℚ),
        (∀ i : ℕ, i ≠ p - 1 → i ≠ p → x i = y i) → POL p x = POL p y) ∧
      ∀ x : ℕ → ℚ,
        jamieDef k l r x =
          ∑ p ∈ Finset.filter
              (fun p => p ∉ Finset.image (fun j => r j + 1) (Finset.Icc 1 (l - 1)))
              (Finset.Icc 2 k),
            POL p x * (1 - x p) * (1 - (1 - x (p - 1)) * x p)

end Audit.A3004s15
