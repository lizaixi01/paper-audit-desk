import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s22

def claim_1 : Prop :=
  ∀ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fintype.card F = 25) (ξ : F)
    (_ : IsPrimitiveRoot ξ 24),
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 5)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C ξ}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 5)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 5)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 21)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 9)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 14)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 13)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 13)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 17)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 9)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 21)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 15)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 3)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 11)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 7)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 7)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 11)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 3)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 15)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 23)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 19)}) ∧
    (∀ j : ℕ, j ≤ 5 →
      Ideal.span {(Polynomial.X ^ 4 - Polynomial.C (ξ ^ 19)) ^ j} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 23)}) ∧
    (∀ j₀ j₁ : ℕ, j₀ ≤ 5 → j₁ ≤ 5 →
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C (ξ ^ 5)) ^ j₀ *
        (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 5)) ^ j₁} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 2)}) ∧
    (∀ j₀ j₁ : ℕ, j₀ ≤ 5 → j₁ ≤ 5 →
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C (ξ ^ 15)) ^ j₀ *
        (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 15)) ^ j₁} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 6)}) ∧
    (∀ j₀ j₁ : ℕ, j₀ ≤ 5 → j₁ ≤ 5 →
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C ξ) ^ j₀ *
        (Polynomial.X ^ 2 + Polynomial.C ξ) ^ j₁} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 10)}) ∧
    (∀ j₀ j₁ : ℕ, j₀ ≤ 5 → j₁ ≤ 5 →
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C (ξ ^ 23)) ^ j₀ *
        (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 23)) ^ j₁} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 14)}) ∧
    (∀ j₀ j₁ : ℕ, j₀ ≤ 5 → j₁ ≤ 5 →
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C (ξ ^ 18)) ^ j₀ *
        (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 18)) ^ j₁} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 18)}) ∧
    (∀ j₀ j₁ : ℕ, j₀ ≤ 5 → j₁ ≤ 5 →
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C (ξ ^ 11)) ^ j₀ *
        (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 11)) ^ j₁} ≤
        Ideal.span {Polynomial.X ^ 20 - Polynomial.C (ξ ^ 22)})

end Audit.A3537s22
