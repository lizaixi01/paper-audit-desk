import Mathlib

set_option autoImplicit false

namespace Audit.A1944s1

noncomputable def gradf (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (((∑ j, x j) - x i) / (n : ℝ))

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : Fin n → ℝ,
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∃ z : Fin n → ℝ,
      (∀ i, z i = ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))) ∧
      (∃ k : ℤ, 0 ≤ k ∧ k ≤ (n : ℤ) - 1 ∧ ∀ i, z i = ((k : ℝ) / (n : ℝ))) ∧
      Real.sqrt (∑ i, (gradf n x i - z i) ^ 2) ≤ 2 / Real.sqrt (n : ℝ)

end Audit.A1944s1
