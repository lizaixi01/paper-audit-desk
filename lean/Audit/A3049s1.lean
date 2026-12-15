import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3049s1

def HasIntegralDenominator {n : ℕ}
    (f : (Fin n → ℚ) → (Fin n → ℚ) → ℚ)
    (M N : Submodule ℤ (Fin n → ℚ)) (detA : ℤ) : Prop :=
  ∀ x ∈ M, ∀ y ∈ N,
    ∃ z : ℤ, f (fun i => x i) (fun j => y j) = (z : ℚ) / (detA : ℚ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (M N : Submodule ℤ (Fin n → ℚ))
    (f : (Fin n → ℚ) → (Fin n → ℚ) → ℚ) (detA : ℤ),
    detA ≠ 0 →
      HasIntegralDenominator f M M detA ∧
      HasIntegralDenominator f M N detA ∧
      HasIntegralDenominator f N M detA

end Audit.A3049s1
