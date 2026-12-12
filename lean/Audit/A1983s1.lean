import Mathlib

set_option autoImplicit false

namespace Audit.A1983s1

def InClass {V : Type} (X1 X2 X3 : V → Prop) (p : ℕ) (x : V) : Prop :=
  (p = 1 ∧ X1 x) ∨ (p = 2 ∧ X2 x) ∨ (p = 3 ∧ X3 x)
def claim_1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V) (v : ℕ → V)
    (X1 X2 X3 : V → Prop) (colW : V → ℕ) (r t0 : ℕ),
    n - 1 = 3 * r + t0 → t0 ≤ 2 →
    (∀ x, x ≠ w → ∃ i, 1 ≤ i ∧ i ≤ n - 1 ∧ x = v i) →
    (∀ i, 1 ≤ i → i ≤ n - 1 → v i ≠ w) →
    (∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → v i = v j → i = j) →
    (∀ x, x ≠ w → (X1 x ∨ X2 x ∨ X3 x) ∧ ¬ (X1 x ∧ X2 x) ∧
      ¬ (X1 x ∧ X3 x) ∧ ¬ (X2 x ∧ X3 x)) →
    (∀ i, 1 ≤ i → i ≤ n - 1 → (X1 (v i) ↔ ∃ j, i = 3 * j + 1)) →
    (∀ i, 1 ≤ i → i ≤ n - 1 → (X2 (v i) ↔ ∃ j, i = 3 * j + 2)) →
    (∀ i, 1 ≤ i → i ≤ n - 1 → (X3 (v i) ↔ ∃ j, i = 3 * j + 3)) →
    (∀ i, 1 ≤ i → i ≤ n - 1 → G.Adj w (v i)) →
    (∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → i ≠ j →
      (G.Adj (v i) (v j) ↔
        ¬ (j = i + 1 ∨ i = j + 1 ∨ (i = 1 ∧ j = n - 1) ∨
          (j = 1 ∧ i = n - 1)))) →
    (∀ x, X1 x → colW x = 1) →
    (∀ x, X2 x → colW x = 2) →
    (∀ x, X3 x → colW x = 3) →
    ∀ (i j k : ℕ) (vl vm vt : V) (p q : ℕ),
      1 ≤ i → i < j → j < k → k ≤ n - 1 →
      w ≠ v i ∧ w ≠ v j ∧ w ≠ v k →
      vl ≠ vm → vt ≠ vl → vt ≠ vm →
      ({vl, vm, vt} : Set V) = {v i, v j, v k} →
      (p = 1 ∨ p = 2 ∨ p = 3) → (q = 1 ∨ q = 2 ∨ q = 3) → p ≠ q →
      InClass X1 X2 X3 p vl → InClass X1 X2 X3 p vm →
      InClass X1 X2 X3 q vt →
      colW vl = colW vm → colW vt ≠ colW vl →
      G.Adj vt vl ∨ G.Adj vt vm

end Audit.A1983s1
