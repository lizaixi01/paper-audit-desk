import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s17

def IsMultiplicative (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n

def IsDirichletCharacter (χ : ℤ → ℂ) : Prop :=
  ∃ q : ℕ, 0 < q ∧
    χ 1 = 1 ∧
    (∀ m n : ℤ, χ (m * n) = χ m * χ n) ∧
    (∀ n : ℤ, χ (n + q) = χ n) ∧
    (∀ n : ℤ, ¬Nat.Coprime n.natAbs q → χ n = 0) ∧
    (∀ n : ℤ, ‖χ n‖ ≤ 1)

def EvaluateAtInteger (g : ℕ → ℂ) (z : ℤ) : ℂ :=
  if 0 < z then g z.natAbs else 0

noncomputable def PrimeCharacterSum
    (g : ℕ → ℂ) (χ : ℤ → ℂ) (t x : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter
      (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ x)
      (Finset.range (Nat.floor x + 1)),
    (1 - (g p * star (χ (p : ℤ)) *
      Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (p : ℝ)) : ℂ))).re) / (p : ℝ)

def IsNonPretentious (g : ℕ → ℂ) (χ : ℤ → ℂ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ t : ℝ, |t| ≤ A * x →
    ε ≤ PrimeCharacterSum g χ t x

noncomputable def LogarithmicCorrelation
    (g₁ g₂ : ℕ → ℂ) (a₁ a₂ : ℕ) (b₁ b₂ : ℤ)
    (omega : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.filter
      (fun n : ℕ => x / omega x < (n : ℝ) ∧ (n : ℝ) ≤ x)
      (Finset.range (Nat.floor x + 1)),
    (EvaluateAtInteger g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
      EvaluateAtInteger g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)

def claim_1 : Prop :=
  ∀ (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (g₁ g₂ : ℕ → ℂ) (omega : ℝ → ℝ),
    0 < a₁ ∧ 0 < a₂ ∧
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 ∧
    IsMultiplicative g₁ ∧
    IsMultiplicative g₂ ∧
    (∀ n : ℕ, ‖g₁ n‖ ≤ 1) ∧
    (∀ n : ℕ, ‖g₂ n‖ ≤ 1) ∧
    (∀ A : ℝ, 1 ≤ A → ∀ χ : ℤ → ℂ, IsDirichletCharacter χ →
      IsNonPretentious g₁ χ A) ∧
    (∀ x : ℝ, 1 ≤ x → 1 ≤ omega x ∧ omega x ≤ x) ∧
    Filter.Tendsto omega Filter.atTop Filter.atTop →
    Filter.Tendsto
      (fun x : ℝ =>
        ‖LogarithmicCorrelation g₁ g₂ a₁ a₂ b₁ b₂ omega x‖ /
          Real.log (omega x))
      Filter.atTop (nhds 0)

end Audit.A3478s17
