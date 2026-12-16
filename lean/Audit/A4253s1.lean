import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s1

open scoped BigOperators

def hasAP (k n : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k,
    ∃ h : a + (i : ℕ) * d < n, (⟨a + (i : ℕ) * d, h⟩ : Fin n) ∈ A

noncomputable def apFreeCount (k n m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powerset.filter
    fun A => A.card = m ∧ ¬ hasAP k n A).card

def claim_1 : Prop :=
  ∀ β : ℝ, 0 < β → ∀ k : ℕ, 2 ≤ k →
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ m : ℕ, C * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) ≤ (m : ℝ) →
        apFreeCount k n m ≤ Nat.choose ⌊β * (n : ℝ)⌋₊ m

end Audit.A4253s1
