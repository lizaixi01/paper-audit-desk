import Mathlib

set_option autoImplicit false

namespace Audit.A1674s1

def FeasibleB (D δ c q : ℕ) : Prop := (D - 2) * c + D * q ≤ δ

def BValue (c q : ℕ) : ℤ := 2 * (c : ℤ) + 3 * (q : ℤ) - 1

def IsBmax (D δ : ℕ) (b : ℤ) : Prop :=
  (∃ c q : ℕ, FeasibleB D δ c q ∧ b = BValue c q) ∧
  (∀ c q : ℕ, FeasibleB D δ c q → BValue c q ≤ b)

def AttainsRatio (D δ : ℕ) (M : ℝ) : Prop :=
  ∃ b : ℤ, IsBmax D δ b ∧ (b : ℝ) / (δ : ℝ) = M

def IsMaxRatio (D : ℕ) (M : ℝ) : Prop :=
  (∃ δ : ℕ, 1 ≤ δ ∧ AttainsRatio D δ M) ∧
  (∀ δ : ℕ, 1 ≤ δ → ∀ b : ℤ, IsBmax D δ b → (b : ℝ) / (δ : ℝ) ≤ M)

def claim_1 : Prop :=
  ∀ D : ℕ, 3 ≤ D →
    ((3 ≤ D ∧ D ≤ 5) →
      IsMaxRatio D (2 / ((D : ℝ) - 2)) ∧
      ∀ δ : ℕ, 1 ≤ δ →
        (AttainsRatio D δ (2 / ((D : ℝ) - 2)) ↔ ∃ n : ℕ, δ = n * (D - 2))) ∧
    (D = 6 →
      IsMaxRatio D (2 / ((D : ℝ) - 2)) ∧
      (2 : ℝ) / ((D : ℝ) - 2) = 3 / (D : ℝ) ∧
      ∀ δ : ℕ, 1 ≤ δ → AttainsRatio D δ (2 / ((D : ℝ) - 2))) ∧
    (7 ≤ D →
      IsMaxRatio D (3 / (D : ℝ)) ∧
      ∀ δ : ℕ, 1 ≤ δ →
        (AttainsRatio D δ (3 / (D : ℝ)) ↔ ∃ n : ℕ, δ = n * D))

end Audit.A1674s1
