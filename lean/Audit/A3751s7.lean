import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s7

open scoped BigOperators

noncomputable def D_CQL {S A : Type*} [Fintype A] (π πβ : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * (π s a / πβ s a - 1)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (T T_hat : S → A → S → ℝ) (r r_hat : S → A → ℝ) (γ Rmax C_r C_T δ α : ℝ)
    (πβ πβ_hat π_star : S → A → ℝ) (d_star : S → ℝ) (D_count : S → ℕ),
    0 < γ → γ < 1 → 0 < δ → δ < 1 → 0 < Rmax → 0 < α →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s a, 0 ≤ πβ s a) → (∀ s, ∑ a, πβ s a = 1) →
    (∀ s a, 0 ≤ πβ_hat s a) → (∀ s, ∑ a, πβ_hat s a = 1) →
    (∀ s a, 0 ≤ π_star s a) → (∀ s, ∑ a, π_star s a = 1) →
    (∀ s, 0 ≤ d_star s) → (∑ s, d_star s = 1) →
    (∀ s a, 0 ≤ T s a) → (∀ s a, ∑ s', T s a s' = 1) →
    (∀ s a, 0 ≤ T_hat s a) → (∀ s a, ∑ s', T_hat s a s' = 1) →
    let J := fun (π : S → A → ℝ) (Tm : S → A → S → ℝ) (rm : S → A → ℝ) =>
      ∑ s, d_star s * (∑ a, π s a * rm s a) / (1 - γ)
    let J_hat := fun (π : S → A → ℝ) => J π T_hat r_hat
    let J_true := fun (π : S → A → ℝ) => J π T r
    (∀ π, J_hat π_star - α / (1 - γ) * ∑ s, d_star s * D_CQL π_star πβ_hat s ≥
          J_hat π - α / (1 - γ) * ∑ s, d_star s * D_CQL π πβ_hat s) →
    J_true π_star ≥ J_true πβ_hat -
      2 * (C_r / (1 - γ) + γ * Rmax * C_T / (1 - γ) ^ 2) *
        ∑ s, d_star s * (Real.sqrt (Fintype.card A) / Real.sqrt (D_count s) *
          Real.sqrt (D_CQL π_star πβ_hat s + 1)) +
      α / (1 - γ) * ∑ s, d_star s * D_CQL π_star πβ_hat s

end Audit.A3751s7
