import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s39

def IsMatching {n : ℕ} (F : Finset (Finset (Fin n))) (M : Finset (Finset (Fin n))) : Prop :=
  M ⊆ F ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

def HasMatchingOfSize {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∃ M : Finset (Finset (Fin n)), M.card = r ∧ IsMatching F M

noncomputable def emcMaximum (n k s : ℕ) : ℕ :=
  sSup {a : ℕ | ∃ F : Finset (Finset (Fin n)),
    F ⊆ Finset.powersetCard k (Finset.univ : Finset (Fin n)) ∧
      ¬ HasMatchingOfSize F (s + 1) ∧ a = F.card}

def emcConclusion (n k s : ℕ) : Prop :=
  emcMaximum n k s = Nat.choose n k - Nat.choose (n - s) k

def claim_1 : Prop :=
  ∀ eps : ℝ, 0 < eps →
    ∃ s0 : ℕ, ∀ s : ℕ, s0 ≤ s →
      ∀ n k : ℕ, 0 < n → 0 < k → 0 < s →
        (s + 1) * k ≤ n →
        (n : ℝ) ≥ (s : ℝ) + ((1666 / 1000 : ℝ) + eps) * (s : ℝ) * ((k : ℝ) - 1) →
          emcConclusion n k s

end Audit.A3526s39
