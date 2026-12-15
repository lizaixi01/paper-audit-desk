import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s18

noncomputable def Gval (g : ℕ → ℂ) (z : ℤ) : ℂ :=
  if 1 ≤ z then g z.toNat else 0

noncomputable def isMultPos (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → g (m * n) = g m * g n

noncomputable def isDirichletChar (χ : ℕ → ℂ) (q : ℕ) : Prop :=
  1 ≤ q ∧ (∀ n : ℕ, χ (n + q) = χ n) ∧ χ 1 = 1 ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → χ (m * n) = χ m * χ n) ∧
    (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)

noncomputable def nonPretentious (g₁ : ℕ → ℂ) (x A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ (χ : ℕ → ℂ) (q : ℕ) (t : ℝ),
    isDirichletChar χ q → (q : ℝ) ≤ A → |t| ≤ A * x →
    A ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)),
      (1 - (g₁ p * starRingEnd ℂ (χ p) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)

noncomputable def corrSum (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (x ω : ℝ) (g₁ g₂ : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1)),
    Gval g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * Gval g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)

def claim_1 : Prop :=
  ∀ (a₁ a₂ : ℕ) (b₁ b₂ : ℤ), 0 < a₁ → 0 < a₂ →
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
    ∀ ε : ℝ, 0 < ε →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
      (∀ (g₁ g₂' : ℕ → ℂ) (x ω : ℝ),
        isMultPos g₁ → isMultPos g₂' →
        (∀ n : ℕ, n ≠ 0 → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, n ≠ 0 → ‖g₂' n‖ = 1) →
        nonPretentious g₁ x A → A ≤ ω → ω ≤ x →
        ‖corrSum a₁ a₂ b₁ b₂ x ω g₁ g₂'‖ ≤ ε * Real.log ω) →
      ∀ (g₁ g₂ : ℕ → ℂ) (x ω : ℝ),
        isMultPos g₁ → isMultPos g₂ →
        (∀ n : ℕ, n ≠ 0 → ‖g₁ n‖ ≤ 1) → (∀ n : ℕ, n ≠ 0 → ‖g₂ n‖ ≤ 1) →
        nonPretentious g₁ x A → A ≤ ω → ω ≤ x →
        ∃ g₂' : ℕ → ℂ, isMultPos g₂' ∧ (∀ n : ℕ, n ≠ 0 → ‖g₂' n‖ = 1) ∧
          ‖corrSum a₁ a₂ b₁ b₂ x ω g₁ g₂‖ ≤ ‖corrSum a₁ a₂ b₁ b₂ x ω g₁ g₂'‖ ∧
          ‖corrSum a₁ a₂ b₁ b₂ x ω g₁ g₂‖ ≤ ε * Real.log ω

end Audit.A3478s18
