import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s19

def evalPos (g : ℕ+ → ℂ) (k : ℤ) : ℂ :=
  if h : 0 < k then g ⟨k.toNat, by omega⟩ else 0

def CompletelyMultiplicativePos (g : ℕ+ → ℂ) : Prop :=
  ∀ m n : ℕ+, g (m * n) = g m * g n

def IsDirichletCharacterPos (q : ℕ+) (χ : ℕ+ → ℂ) : Prop :=
  CompletelyMultiplicativePos χ ∧
  (∀ m n : ℕ+, Int.ModEq (q : ℕ) (m : ℕ) (n : ℕ) → χ m = χ n) ∧
  (∀ m : ℕ+, Nat.Coprime (m : ℕ) (q : ℕ) → ‖χ m‖ = 1) ∧
  (∀ m : ℕ+, ¬ Nat.Coprime (m : ℕ) (q : ℕ) → χ m = 0)

def claim_1 : Prop :=
  ∀ (a : ℕ+) (b h : ℤ), h ≠ 0 →
  ∀ eps : ℝ, 0 < eps →
  ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A →
  ∀ x ω : ℝ, x ≥ x / Real.log x ∧ x / Real.log x ≥ ω ∧ ω ≥ A →
  ∀ g₁ g₂ : ℕ+ → ℂ,
  (∀ n : ℕ+, ‖g₁ n‖ = 1) →
  (∀ n : ℕ+, ‖g₂ n‖ = 1) →
  CompletelyMultiplicativePos g₁ →
  CompletelyMultiplicativePos g₂ →
  (∀ (q : ℕ+) (χ : ℕ+ → ℂ), ((q : ℕ) : ℝ) ≤ A → IsDirichletCharacterPos q χ →
    ∀ t : ℝ, |t| ≤ A * x →
    A ≤ ∑ p ∈ Finset.filter (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1)),
      (1 - (evalPos g₁ (p : ℤ) * star (evalPos χ (p : ℤ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)))).re) / (p : ℝ)) →
  ‖∑ n ∈ Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x ∧
      0 < ((a : ℕ) : ℤ) * (n : ℤ) + b ∧ 0 < ((a : ℕ) : ℤ) * (n : ℤ) + b + h)
      (Finset.Icc 1 ⌊x⌋₊),
    evalPos g₁ (((a : ℕ) : ℤ) * (n : ℤ) + b) *
    evalPos g₂ (((a : ℕ) : ℤ) * (n : ℤ) + b + h) / (n : ℂ)‖ ≤ eps * Real.log ω

end Audit.A3478s19
