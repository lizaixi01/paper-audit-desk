import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s20

def polyDegLt (F : Type) [Semiring F] (n : ℕ) : Set (Polynomial F) :=
  {p | Polynomial.degree p < (n : WithBot ℕ)}

def isSolutionMain {R : Type} [AddCommMonoid R] [Mul R]
    (c₁ c₂ c₃ x₁ x₂ x₃ : R) : Prop :=
  c₁ * x₁ + c₂ * x₂ + c₃ * x₃ = 0

def isTrivialSolution {R : Type} (x₁ x₂ x₃ : R) : Prop :=
  x₁ = x₂ ∧ x₂ = x₃

def hasNontrivialSolution {R : Type} [AddCommMonoid R] [Mul R]
    (c₁ c₂ c₃ : R) (A : Finset R) : Prop :=
  ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
    isSolutionMain c₁ c₂ c₃ x₁ x₂ x₃ ∧ ¬isTrivialSolution x₁ x₂ x₃

def claim_1 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F], Fintype.card F = q →
    ∀ (c₁ c₂ c₃ : Polynomial F),
      c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₁ + c₂ + c₃ = 0 →
        ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ A : Finset (Polynomial F),
            (∀ x ∈ A, x ∈ polyDegLt F n) →
            ¬hasNontrivialSolution c₁ c₂ c₃ A →
            (A.card : ℝ) ≤ C * (((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (q : ℝ) ^ n)

end Audit.A3491s20
