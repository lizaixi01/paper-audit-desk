import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s19

def CompletelyMultiplicative (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, g (m * n) = g m * g n
def IsDirichletCharacter (χ : ℤ → ℂ) (A : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ A ∧ (∀ m : ℤ, χ (m + q) = χ m) ∧
    (∀ m n : ℤ, χ (m * n) = χ m * χ n) ∧ χ 1 = 1 ∧
    (∀ m : ℤ, Int.gcd m q ≠ 1 → χ m = 0)
def claim_1 : Prop :=
  ∀ (a : ℕ) (b h : ℤ), h ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
      ∀ x ω : ℝ, x ≥ x / Real.log x ∧ x / Real.log x ≥ ω ∧ ω ≥ A →
        ∀ g₁ g₂ : ℕ → ℂ,
          (∀ n : ℕ, ‖g₁ n‖ = 1) → (∀ n : ℕ, ‖g₂ n‖ = 1) →
          CompletelyMultiplicative g₁ → CompletelyMultiplicative g₂ →
          (∀ χ : ℤ → ℂ, IsDirichletCharacter χ A →
            ∀ t : ℝ, |t| ≤ A * x →
              A ≤ ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime,
                (1 - (g₁ p * star (χ (p : ℤ)) *
                  ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)) →
          ‖∑ n ∈ Finset.Ioc ⌊x / ω⌋₊ ⌊x⌋₊,
              (g₁ (((a : ℤ) * (n : ℤ) + b).toNat) *
                g₂ (((a : ℤ) * (n : ℤ) + b + h).toNat)) / (n : ℂ)‖ ≤
            ε * Real.log ω

end Audit.A3478s19
