import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s39

def noMatchingOfSize {n : ℕ} (F : Finset (Finset (Fin n))) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset (Fin n)),
    M ⊆ F → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ s

def emcEq (n k s : ℕ) : Prop :=
  (∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → noMatchingOfSize F s →
    F.card ≤ Nat.choose n k - Nat.choose (n - s) k) ∧
  (∃ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) ∧ noMatchingOfSize F s ∧
    F.card = Nat.choose n k - Nat.choose (n - s) k)

def claim_1 : Prop :=
  (∀ ε : ℝ, 0 < ε →
    ∃ s0 : ℕ, ∀ (n k s : ℕ),
      0 < k → 0 < s → k * (s + 1) ≤ n →
      s0 ≤ s →
      (s : ℝ) + (1666 / 1000 + ε) * (s : ℝ) * ((k : ℝ) - 1) ≤ (n : ℝ) →
      emcEq n k s) →
  ∃ s0 : ℕ, ∀ (n k s : ℕ),
    0 < k → 0 < s → k * (s + 1) ≤ n →
    s0 ≤ s →
    (5 / 3 : ℝ) * (s : ℝ) * (k : ℝ) - (2 / 3 : ℝ) * (s : ℝ) ≤ (n : ℝ) →
    emcEq n k s

end Audit.A3526s39
