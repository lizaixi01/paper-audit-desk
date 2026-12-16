import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s18

def IsMultiplicativeFun (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → g (m * n) = g m * g n

def IsDirichletCharacterOfPeriod (χ : ℕ → ℂ) (q : ℕ) : Prop :=
  1 ≤ q ∧ (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n) ∧
    (∀ n : ℕ, n ≠ 0 → χ (n + q) = χ n) ∧
    (∀ n : ℕ, n ≠ 0 → Nat.Coprime n q → ‖χ n‖ = 1) ∧
    (∀ n : ℕ, n ≠ 0 → ¬Nat.Coprime n q → χ n = 0)

def NonPretentious (g₁ : ℕ → ℂ) (A x : ℝ) : Prop :=
  ∀ χ : ℕ → ℂ, ∀ q : ℕ, (q : ℝ) ≤ A → IsDirichletCharacterOfPeriod χ q →
    ∀ t : ℝ, |t| ≤ A * x →
      A ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)),
        (1 - (g₁ p * star (χ p) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)

def ElliottHypotheses (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (A x ω : ℝ) (g₁ g₂ : ℕ → ℂ) : Prop :=
  1 ≤ a₁ ∧ 1 ≤ a₂ ∧ (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 ∧
    (∀ n : ℕ, ‖g₁ n‖ ≤ 1) ∧ (∀ n : ℕ, ‖g₂ n‖ ≤ 1) ∧
    IsMultiplicativeFun g₁ ∧ IsMultiplicativeFun g₂ ∧
    x ≥ ω ∧ ω ≥ A ∧ NonPretentious g₁ A x

def ElliottConclusion (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (eps ω x : ℝ) (g₁ g₂ : ℕ → ℂ) : Prop :=
  ‖∑ n ∈ Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x)
      (Finset.range (⌊x⌋₊ + 1)),
      (g₁ (Int.toNat ((a₁ : ℤ) * (n : ℤ) + b₁)) *
        g₂ (Int.toNat ((a₂ : ℤ) * (n : ℤ) + b₂))) / (n : ℂ)‖ ≤ eps * Real.log ω

def ElliottUnitG2Statement : Prop :=
  ∀ a₁ a₂ : ℕ, ∀ b₁ b₂ : ℤ, ∀ eps : ℝ, 0 < eps →
    ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A → ∀ x ω : ℝ, ∀ g₁ g₂ : ℕ → ℂ,
      ElliottHypotheses a₁ a₂ b₁ b₂ A x ω g₁ g₂ →
      (∀ n : ℕ, ‖g₁ n‖ = 1) → (∀ n : ℕ, ‖g₂ n‖ = 1) →
      ElliottConclusion a₁ a₂ b₁ b₂ eps ω x g₁ g₂

def ElliottGeneralStatementAfterG1Reduction : Prop :=
  ∀ a₁ a₂ : ℕ, ∀ b₁ b₂ : ℤ, ∀ eps : ℝ, 0 < eps →
    ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A → ∀ x ω : ℝ, ∀ g₁ g₂ : ℕ → ℂ,
      ElliottHypotheses a₁ a₂ b₁ b₂ A x ω g₁ g₂ →
      (∀ n : ℕ, ‖g₁ n‖ = 1) →
      ElliottConclusion a₁ a₂ b₁ b₂ eps ω x g₁ g₂

def claim_1 : Prop :=
  ElliottUnitG2Statement → ElliottGeneralStatementAfterG1Reduction

end Audit.A3478s18
