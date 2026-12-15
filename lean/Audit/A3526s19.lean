import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s19

def claim_1 : Prop :=
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
    ∀ n k d : ℕ, 1 ≤ d → d ≤ k - 1 → s * k ≤ n →
      ((n - d : ℕ) : ℝ) ≥ (5 / 3 : ℝ) * ((k - d : ℕ) : ℝ) * (s : ℝ) - (2 / 3 : ℝ) * (s : ℝ) →
      (∀ F : Finset (Finset (Fin n)),
        (∀ A ∈ F, A.card = k) →
        (∀ w : Finset (Fin n) → ℝ,
          (∀ A ∈ F, (0 : ℝ) ≤ w A) →
          (∀ A ∈ F, w A ≤ 1) →
          (∀ v : Fin n, ∑ A ∈ F.filter (fun A => v ∈ A), w A ≤ 1) →
          ∑ A ∈ F, w A ≤ (s : ℝ)) →
        ∃ S : Finset (Fin n), S.card = d ∧
          (F.filter (fun A => S ⊆ A)).card ≤
            Nat.choose (n - d) (k - d) - Nat.choose (n - s - d) (k - d)) ∧
      (∃ F : Finset (Finset (Fin n)),
        (∀ A ∈ F, A.card = k) ∧
        (∀ w : Finset (Fin n) → ℝ,
          (∀ A ∈ F, (0 : ℝ) ≤ w A) →
          (∀ A ∈ F, w A ≤ 1) →
          (∀ v : Fin n, ∑ A ∈ F.filter (fun A => v ∈ A), w A ≤ 1) →
          ∑ A ∈ F, w A ≤ (s : ℝ)) ∧
        ∀ S : Finset (Fin n), S.card = d →
          (F.filter (fun A => S ⊆ A)).card ≥
            Nat.choose (n - d) (k - d) - Nat.choose (n - s - d) (k - d))

end Audit.A3526s19
