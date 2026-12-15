import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s1

def claim_1 : Prop :=
  ∀ (R T c : ℝ) (α : ℝ → ℝ),
  R > 0 → c ≥ R →
  let β : ℝ → ℝ := fun t ↦ max 0 (R * (t - T))
  let Δ : ℝ := T + sSup {x | ∃ t ≥ (0 : ℝ), x = α t / R - t}
  ∀ (A l Q : ℕ → ℝ),
  (∀ n ≥ 1, l n > 0) →
  (∀ n ≥ 1, A n ≤ A (n + 1)) →
  (∀ n ≥ 1, Q n ≤ Q (n + 1)) →
  (∀ s t : ℝ, s < t → (∑' k : ℕ, if k ≥ 1 ∧ s < A k ∧ A k ≤ t then l k else 0) ≤ α (t - s)) →
  (∀ t : ℝ, t ≥ 0 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧
    (∑' k : ℕ, if k ≥ 1 ∧ Q k + l k / c < t then l k else 0) ≥
    (∑' k : ℕ, if k ≥ 1 ∧ A k < s then l k else 0) + β (t - s)) →
  ∀ n ≥ 1, Q n + l n / c - A n ≤ Δ - l n * (1 / R - 1 / c)

end Audit.A3892s1
