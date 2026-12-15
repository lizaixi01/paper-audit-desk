import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s1

def AdditiveCharacter {α : Type} [Field α] (χ : α → ℂ) : Prop :=
  (∀ x y : α, χ (x + y) = χ x * χ y) ∧
  (∀ x : α, χ x ≠ 0) ∧
  ¬ (∀ x : α, χ x = 1)

def quadraticCharacter {α : Type} [Field α] [DecidableEq α] [Fintype α] (x : α) : ℂ :=
  if x = 0 then
    0
  else if ∃ y : α, y * y = x then
    1
  else
    -1

def gaussianSum {α : Type} [Fintype α] [Field α] [DecidableEq α]
    (η χ : α → ℂ) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : α => x ≠ 0), η x * χ x

def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [Field α] [DecidableEq α]
    (p q : Nat) (s : Nat),
    Nat.Prime p → 0 < s → q = p ^ s → Odd q → Nat.card α = q →
    ∀ (χ : α → ℂ), AdditiveCharacter χ →
    ∀ (a₂ a₁ a₀ : α) (f : Polynomial α),
      f = Polynomial.C a₂ * Polynomial.X ^ 2 +
            Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ →
      a₂ ≠ 0 →
      (∑ c : α, χ (f.eval c)) =
        χ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) *
          quadraticCharacter a₂ * gaussianSum quadraticCharacter χ

end Audit.A3443s1
