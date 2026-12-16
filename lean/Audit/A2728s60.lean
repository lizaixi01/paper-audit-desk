import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2728s60

noncomputable def Pval (a : ℕ) : ℕ :=
  (a.primeFactors.max).getD 0

noncomputable def La (a : ℕ) : Set ℕ :=
  {n | ∃ b : ℕ, n = b * a ∧ ∀ p : ℕ, Nat.Prime p → p ∣ b → Pval a ≤ p}

noncomputable def dLa (a : ℕ) : ℝ :=
  (a : ℝ)⁻¹ * ∏ p ∈ Finset.filter Nat.Prime (Finset.Iio (Pval a)), (1 - (p : ℝ)⁻¹)

noncomputable def fval (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.log (n : ℝ))⁻¹

noncomputable def fset (A : Set ℕ) : ℝ :=
  ∑' x : A, fval (x : ℕ)

def Lprimitive (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 1 < a ∧ ∀ a' ∈ A, a ≠ a' → a' ∉ La a

def claim_1 : Prop :=
  ∀ A : Set ℕ, Lprimitive A → ∀ q : ℕ, Nat.Prime q → q ∉ A →
    fset (A ∩ La q) < max (fval q) (Real.exp Real.eulerMascheroniConstant * dLa q)

end Audit.A2728s60
