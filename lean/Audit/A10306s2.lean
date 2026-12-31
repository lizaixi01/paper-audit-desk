import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10306s2

def ContainsKst (n s t : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A B : Finset (Fin n),
    A.card = s ∧ B.card = t ∧
    (∀ x, x ∈ A → x ∈ B → False) ∧
    (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)

noncomputable def cliqueCount (n m : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {A : Finset (Fin n) //
    A.card = m ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v}

noncomputable def exKmKst (n m s t : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ G : SimpleGraph (Fin n),
    ¬ ContainsKst n s t G ∧ cliqueCount n m G = r}

noncomputable def coefficientKmKst (m s t : ℕ) : ℝ :=
  (((Nat.factorial (m - s) : ℝ) *
      Real.rpow ((t - 1 : ℕ) : ℝ) (((s - 1 : ℕ) : ℝ) / 2)) /
    (Nat.factorial m : ℝ)) *
    (Nat.choose (t - 1) (m - s) : ℝ)

def claim_1 : Prop :=
  ∀ (m s t : ℕ), 1 ≤ s → s ≤ t → s ≤ m → t + s > m →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (exKmKst n m s t : ℝ) ≤
        (1 + ε) * coefficientKmKst m s t *
          Real.rpow (n : ℝ) (((s + 1 : ℕ) : ℝ) / 2)

end Audit.A10306s2
