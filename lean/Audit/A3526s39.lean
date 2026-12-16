import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s39

noncomputable def matchingNumber (n k : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  sSup {m : ℕ | ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = m ∧
    (∀ A ∈ M, A.card = k) ∧
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)}

noncomputable def emcMax (n k s : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) ∧ matchingNumber n k F < s + 1 ∧ F.card = m}

def claim_1 : Prop :=
  (∀ eps : ℝ, 0 < eps → ∃ s0 : ℕ, ∀ s k n : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    s0 ≤ s →
    (s : ℝ) + (1.666 + eps) * (s : ℝ) * ((k : ℝ) - 1) ≤ (n : ℝ) →
    emcMax n k s = Nat.choose n k - Nat.choose (n - s) k) →
  (∃ s0 : ℕ, ∀ s k n : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s0 ≤ s →
    (5 / 3 : ℝ) * (s : ℝ) * (k : ℝ) - (2 / 3 : ℝ) * (s : ℝ) ≤ (n : ℝ) →
    emcMax n k s = Nat.choose n k - Nat.choose (n - s) k)

end Audit.A3526s39
