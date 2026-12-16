import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s3

def DirichletCharacter (n : ℕ) (χ : ℤ → ℂ) : Prop :=
  (∀ a : ℤ, χ a = 0 ↔ Nat.gcd (Int.natAbs a) n ≠ 1) ∧
  (∀ a : ℤ, χ (a + (n : ℤ)) = χ a) ∧
  (∀ a b : ℤ, χ (a * b) = χ a * χ b) ∧
  χ 1 = 1

def PrimitiveCharacter (n : ℕ) (χ : ℤ → ℂ) : Prop :=
  DirichletCharacter n χ ∧
  ∀ d : ℕ, d ∣ n → d < n → ¬ (∃ ψ : ℤ → ℂ, DirichletCharacter d ψ ∧
    ∀ a : ℤ, Nat.gcd (Int.natAbs a) n = 1 → χ a = ψ a)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ χ : ℤ → ℂ, PrimitiveCharacter n χ →
      ∀ e : ℕ, e ∣ n → e < n →
        ∀ s : ℤ,
          (Finset.filter (fun (a : ℕ) => (e : ℤ) ∣ ((a : ℤ) - s)) (Finset.Icc 1 n)).sum (fun (a : ℕ) => χ (a : ℤ)) = 0

end Audit.A3485s3
