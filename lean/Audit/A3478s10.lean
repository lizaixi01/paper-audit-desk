import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s10

noncomputable def MultiplicativeOnPositive (g : ℤ → ℂ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
    g (m * n) = g m * g n

noncomputable def CompletelyMultiplicativeOnPositive (g : ℤ → ℂ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n

noncomputable def PrimeTerms (x : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor x + 1)).filter (fun p => 2 ≤ p ∧ Nat.Prime p)

noncomputable def ElliottSum (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (x ω : ℝ)
    (g₁ g₂ : ℤ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Ioo (Nat.floor (x / ω)) (Nat.floor x),
    g₁ (a₁ * (n : ℤ) + b₁) * g₂ (a₂ * (n : ℤ) + b₂) / (n : ℝ)

noncomputable def NonPretentious (A x : ℝ) (g₁ : ℤ → ℂ) : Prop :=
  ∀ (χ : ℤ → ℂ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ A →
    (∀ n : ℤ, 1 ≤ n → ‖χ n‖ = 1) →
    ∀ t : ℝ, |t| ≤ A * x →
      A ≤ ∑ p ∈ PrimeTerms x,
        (1 - (g₁ p * starRingEnd ℂ (χ p) *
          ((2 * Real.pi * (p : ℝ)⁻¹ * t) * Complex.I).exp).re) / (p : ℝ)

noncomputable def BoundedMultiplicativeElliott : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ) ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 0 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℤ → ℂ),
        MultiplicativeOnPositive g₁ → MultiplicativeOnPositive g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ ≤ 1) →
        NonPretentious A x g₁ →
        ‖ElliottSum a₁ a₂ b₁ b₂ x ω g₁ g₂‖ ≤ ε * Real.log ω

noncomputable def CompletelyMultiplicativeElliott : Prop :=
  ∀ (a₁ a₂ : ℕ), 1 ≤ a₁ → 1 ≤ a₂ →
  ∀ (b₁ b₂ : ℤ), (a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ) ≠ 0 →
  ∀ (ε : ℝ), 0 < ε →
    ∃ A : ℝ, 0 < A ∧
      ∀ (x ω : ℝ), A ≤ ω → ω ≤ x →
      ∀ (g₁ g₂ : ℤ → ℂ),
        CompletelyMultiplicativeOnPositive g₁ →
        MultiplicativeOnPositive g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) →
        (∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) →
        NonPretentious A x g₁ →
        ‖ElliottSum a₁ a₂ b₁ b₂ x ω g₁ g₂‖ ≤ ε * Real.log ω

noncomputable def claim_1 : Prop :=
  BoundedMultiplicativeElliott → CompletelyMultiplicativeElliott

end Audit.A3478s10
