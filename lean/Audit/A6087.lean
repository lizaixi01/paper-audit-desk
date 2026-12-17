import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6087

def psiSet (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}

def fSet (B : ℝ) : Set ℚ :=
  {q | ∃ (b a : ℕ), b ∈ psiSet B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
    q = (a : ℚ) / (b : ℚ)}

def claim_5 : Prop :=
  ∀ (r : ℚ) (s : ℕ) (B : ℝ), 0 < r → 1 ≤ Nat.card (fSet B) →
    0 < ((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (Nat.card (fSet B) : ℝ) →
    ∃! x₀ : ℝ, 0 < x₀ ∧
      (((x₀ + (2 * (r : ℝ) + 1)) / x₀) ^ Nat.card (fSet B) *
        ((x₀ + (r : ℝ)) / (x₀ + (r : ℝ) + 1)) ^ (s + 1) = 1) ∧
      (∀ x : ℝ, 0 < x → x < x₀ → 1 <
        (((x + (2 * (r : ℝ) + 1)) / x) ^ Nat.card (fSet B) *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1))) ∧
      (∀ x : ℝ, x₀ < x →
        (((x + (2 * (r : ℝ) + 1)) / x) ^ Nat.card (fSet B) *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)) < 1) ∧
      x₀ < ((r : ℝ) * ((r : ℝ) + 1) * (Nat.card (fSet B) : ℝ)) /
        (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (Nat.card (fSet B) : ℝ))

end Audit.A6087
