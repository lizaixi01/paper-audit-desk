import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s26

noncomputable def divisorSum (k : ℕ) : ℂ := ∑ d ∈ Nat.divisors k, (d : ℂ)

noncomputable def paperQ (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)

noncomputable def paperE2 (τ : ℂ) : ℂ :=
  1 - 24 * ∑' k : ℕ, divisorSum (k + 1) * paperQ τ ^ (k + 1)

noncomputable def paperE2n (n : ℕ) (τ : ℂ) : ℂ :=
  (paperE2 (n * τ) - paperE2 τ) / ((n : ℂ) - 1)

def paperGammaZero (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M 1 0 % (n : ℤ) = 0

noncomputable def paperWeightTwoAt (n : ℕ) (τ : ℂ) : Prop :=
  ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    paperGammaZero n (M : Matrix (Fin 2) (Fin 2) ℤ) →
      M 1 0 = 0 ∨
      paperE2n n ((M 0 0 * τ + M 0 1) / (M 1 0 * τ + M 1 1)) =
        ((M 1 0 : ℂ) * τ + M 1 1) ^ 2 *
          paperE2n n τ

noncomputable def paperQuasiModularAt (τ : ℂ) : Prop :=
  ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    M 1 0 = 0 ∨
    paperE2 ((M 0 0 * τ + M 0 1) / (M 1 0 * τ + M 1 1)) =
      ((M 1 0 : ℂ) * τ + M 1 1) ^ 2 * paperE2 τ -
        (12 / (2 * Real.pi * Complex.I)) * (M 1 0 : ℂ) *
          ((M 1 0 : ℂ) * τ + M 1 1)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), n > 1 →
    ∀ τ : ℂ,
      paperE2n n τ =
        1 + (24 / ((n : ℂ) - 1)) *
          ∑' k : ℕ,
            divisorSum (k + 1) *
              (paperQ τ ^ (k + 1) - paperQ τ ^ (n * (k + 1)))
      ∧ paperWeightTwoAt n τ
      ∧ paperQuasiModularAt τ

end Audit.A2892s26
