import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s2

open scoped BigOperators

def hasAP (k n : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k,
    ∃ h : a + (i : ℕ) * d < n, (⟨a + (i : ℕ) * d, h⟩ : Fin n) ∈ A

def isSzemeredi {n : ℕ} (δ : ℝ) (k : ℕ) (A : Finset (Fin n)) : Prop :=
  ∀ B : Finset (Fin n), B ⊆ A → δ * (A.card : ℝ) ≤ (B.card : ℝ) →
    hasAP k n B

noncomputable def bernoulliProb {n : ℕ} (p : ℝ)
    (E : Finset (Fin n) → Prop) : ℝ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
    if E A then p ^ A.card * (1 - p) ^ (n - A.card) else 0

def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ k : ℕ, 2 ≤ k →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → ℝ,
      (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ᶠ n : ℕ in Filter.atTop,
        C * (n : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) ≤ p n * (n : ℝ)) →
      Filter.Tendsto
        (fun n : ℕ => bernoulliProb (n := n) (p n)
          (fun A : Finset (Fin n) => isSzemeredi (n := n) δ k A))
        Filter.atTop (nhds 1)

end Audit.A4253s2
